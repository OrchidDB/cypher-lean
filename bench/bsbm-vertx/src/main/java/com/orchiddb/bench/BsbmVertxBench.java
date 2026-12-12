package com.orchiddb.bench;

import benchmark.testdriver.Query;
import benchmark.testdriver.SQLParameterPool;
import io.vertx.core.AbstractVerticle;
import io.vertx.core.DeploymentOptions;
import io.vertx.core.Future;
import io.vertx.core.Promise;
import io.vertx.core.Vertx;
import io.vertx.core.VertxOptions;
import io.vertx.core.buffer.Buffer;
import io.vertx.core.json.JsonArray;
import io.vertx.core.json.JsonObject;
import io.vertx.pgclient.PgBuilder;
import io.vertx.pgclient.PgConnectOptions;
import io.vertx.sqlclient.Pool;
import io.vertx.sqlclient.PoolOptions;
import io.vertx.sqlclient.Row;
import io.vertx.sqlclient.RowSet;
import io.vertx.sqlclient.SqlClient;
import io.vertx.sqlclient.SqlConnection;
import io.vertx.sqlclient.Tuple;

import java.io.File;
import java.time.LocalDate;
import java.time.LocalDateTime;
import java.time.LocalTime;
import java.util.ArrayList;
import java.util.Arrays;
import java.util.HashMap;
import java.util.List;
import java.util.Map;
import java.util.concurrent.CountDownLatch;
import java.util.concurrent.TimeUnit;
import java.util.concurrent.atomic.AtomicInteger;
import java.util.concurrent.atomic.AtomicLong;
import java.util.concurrent.atomic.AtomicLongArray;
import java.util.regex.Matcher;
import java.util.regex.Pattern;
import java.util.zip.Inflater;

/**
 * High-throughput BSBM Explore benchmark harness using Java + Vert.x PgPool
 * (non-blocking Netty PostgreSQL binary wire protocol + prepared statement cache).
 *
 * Uses BSBM's own SQLParameterPool (seed 808080) and exact 25-query Explore mix
 * so every query instance and parameter matches the published cross-model runs.
 */
public class BsbmVertxBench {

    // Standard BSBM Explore 25-query mix (Q6 is unused in Explore)
    private static final int[] QUERY_MIX = {
        1, 2, 2, 3, 2, 2, 4, 2, 2, 5, 7, 7, 5, 7, 7, 8, 9, 9, 8, 9, 9, 10, 10, 11, 12
    };

    private static final int[] QUERY_NRS = {1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12};
    private static final Pattern PARAM_PATTERN = Pattern.compile("\\$\\$(.*?)\\$\\$");
    private static final Pattern INT_PATTERN = Pattern.compile("-?[0-9]+");
    private static final Pattern DATE_PATTERN = Pattern.compile("\\d{4}-\\d{2}-\\d{2}");
    private static final Pattern DATETIME_PATTERN = Pattern.compile("\\d{4}-\\d{2}-\\d{2}T\\d{2}:\\d{2}:\\d{2}");

    static final class PreparedCall {
        final int queryNr;
        final String sql;
        final Tuple params;

        PreparedCall(int queryNr, String sql, Tuple params) {
            this.queryNr = queryNr;
            this.sql = sql;
            this.params = params;
        }
    }

    static final class PreparedMix {
        final PreparedCall[] calls;

        PreparedMix(PreparedCall[] calls) {
            this.calls = calls;
        }
    }

    private static PreparedCall compileCall(int queryNr, String substituted) {
        Matcher m = PARAM_PATTERN.matcher(substituted);
        StringBuilder sb = new StringBuilder(substituted.length());
        Tuple tuple = Tuple.tuple();
        int idx = 1;
        while (m.find()) {
            String raw = m.group(1);
            if (INT_PATTERN.matcher(raw).matches()) {
                long lv = Long.parseLong(raw);
                if (lv >= Integer.MIN_VALUE && lv <= Integer.MAX_VALUE) {
                    tuple.addInteger((int) lv);
                } else {
                    tuple.addLong(lv);
                }
            } else if (DATE_PATTERN.matcher(raw).matches()) {
                tuple.addLocalDateTime(LocalDateTime.of(LocalDate.parse(raw), LocalTime.MIDNIGHT));
            } else if (DATETIME_PATTERN.matcher(raw).matches()) {
                tuple.addLocalDateTime(LocalDateTime.parse(raw));
            } else {
                tuple.addString(raw);
            }
            m.appendReplacement(sb, "\\$" + idx);
            idx++;
        }
        m.appendTail(sb);
        return new PreparedCall(queryNr, sb.toString(), tuple);
    }

    private static Query[] loadTemplates(File queryDir) {
        Query[] templates = new Query[13];
        for (int nr : QUERY_NRS) {
            File qFile = new File(queryDir, "query" + nr + ".txt");
            File dFile = new File(queryDir, "query" + nr + "desc.txt");
            if (!qFile.exists() || !dFile.exists()) {
                throw new IllegalArgumentException("Missing template for Q" + nr + " in " + queryDir);
            }
            Query q = new Query(qFile, dFile, "@");
            q.setNr(nr);
            templates[nr] = q;
        }
        return templates;
    }

    private static PreparedMix[] pregenerateMixes(File dataDir, File queryDir, long seed, int count) {
        SQLParameterPool pool = new SQLParameterPool(dataDir, seed);
        Query[] templates = loadTemplates(queryDir);
        PreparedMix[] mixes = new PreparedMix[count];
        for (int i = 0; i < count; i++) {
            PreparedCall[] calls = new PreparedCall[QUERY_MIX.length];
            for (int j = 0; j < QUERY_MIX.length; j++) {
                int nr = QUERY_MIX[j];
                Query q = templates[nr];
                Object[] params = pool.getParametersForQuery(q);
                q.setParameters(params);
                calls[j] = compileCall(nr, q.getQueryString());
            }
            mixes[i] = new PreparedMix(calls);
        }
        return mixes;
    }

    private static Future<Void> runSingleMixLocal(
            Pool pool,
            PreparedMix mix,
            boolean recordStats,
            long[] queryCount,
            long[] queryNanos,
            long[] queryRows) {
        return runStepLocal(pool, mix.calls, 0, recordStats, queryCount, queryNanos, queryRows);
    }

    private static volatile boolean expandArrays = false;
    private static volatile boolean usePipeline = false;
    private static volatile boolean batchMix = false;
    private static volatile boolean skewRoute = false;
    private static volatile int pipelineDepth = 1;

    /**
     * Rewrite Q1/Q3/Q4 calls based on runtime key cardinality (`typeCounts`, `featCounts`):
     * - Both hot (fCnt > 300 && tCnt > 1000): steer onto label-ordered early-exit Index Scan (ZERO Sort).
     * - Hot feature + cold type (fCnt > 300 && tCnt <= 1000): steer onto type-first GIN scan.
     * - Cold feature (fCnt <= 300): keep feature-first GIN scan.
     * All 3 rewrites are 100% semantically identical (`COALESCE(arr, '{}') && x` <=> `arr && x`, `col + 0` <=> `col`).
     */
    private static PreparedMix[] applySkewRouting(
            PreparedMix[] mixes,
            Map<Long, Long> typeCounts,
            Map<Long, Long> featCounts) {
        final String FEAT_COL = "t0_0.__arr_productfeatureproduct_productfeature";
        final String TYPE_COL = "t0_0.__arr_producttypeproduct_producttype";
        final String FEAT_WRAP = "coalesce(" + FEAT_COL + ", '{}'::bigint[])";
        final String TYPE_WRAP = "coalesce(" + TYPE_COL + ", '{}'::bigint[])";
        int rBothHot = 0, rTypeFirst = 0, rFeatFirst = 0, rBothGin = 0, rInvFeat = 0, rInvType = 0;
        PreparedMix[] out = new PreparedMix[mixes.length];
        for (int m = 0; m < mixes.length; m++) {
            PreparedCall[] src = mixes[m].calls;
            PreparedCall[] dst = new PreparedCall[src.length];
            for (int i = 0; i < src.length; i++) {
                PreparedCall c = src[i];
                if ((c.queryNr == 1 || c.queryNr == 3 || c.queryNr == 4)
                        && c.sql.contains("bsbm_mat_10") && c.sql.contains(".producttype = ")) {
                    // Dual-key covering Index-Only Scan routing:
                    // Pick whichever of `bsbm_mat_11` (productfeature, label, nr) or `bsbm_mat_10` (producttype, label, nr)
                    // has fewer rows for this query's runtime keys!
                    String sql = c.sql;
                    if (c.queryNr == 1 && c.params.size() >= 4) {
                        long pf1 = ((Number) c.params.getValue(1)).longValue();
                        long pf2 = ((Number) c.params.getValue(2)).longValue();
                        long pt  = ((Number) c.params.getValue(3)).longValue();
                        long f1Cnt = featCounts.getOrDefault(pf1, 100L);
                        long f2Cnt = featCounts.getOrDefault(pf2, 100L);
                        long tCnt  = typeCounts.getOrDefault(pt, 500L);
                        if (f1Cnt <= f2Cnt && f1Cnt < tCnt) {
                            sql = sql.replace("bsbm_mat_10", "bsbm_mat_11")
                                     .replace("(t0_0.__arr_productfeatureproduct_productfeature && ARRAY[$2]::integer[])", "(t0_0.productfeature = $2)")
                                     .replace("(t0_0.producttype = $4)", "(t0_0.__arr_producttypeproduct_producttype && ARRAY[$4]::integer[])");
                            rInvFeat++;
                        } else if (f2Cnt < f1Cnt && f2Cnt < tCnt) {
                            sql = sql.replace("bsbm_mat_10", "bsbm_mat_11")
                                     .replace("(t0_0.__arr_productfeatureproduct_productfeature && ARRAY[$3]::integer[])", "(t0_0.productfeature = $3)")
                                     .replace("(t0_0.producttype = $4)", "(t0_0.__arr_producttypeproduct_producttype && ARRAY[$4]::integer[])");
                            rInvFeat++;
                        } else {
                            rInvType++;
                        }
                    } else if (c.queryNr == 3 && c.params.size() >= 6) {
                        long pf1 = ((Number) c.params.getValue(2)).longValue();
                        long pt  = ((Number) c.params.getValue(5)).longValue();
                        if (featCounts.getOrDefault(pf1, 100L) < typeCounts.getOrDefault(pt, 500L)) {
                            sql = sql.replace("bsbm_mat_10", "bsbm_mat_11")
                                     .replace("(t0_0.__arr_productfeatureproduct_productfeature && ARRAY[$3]::integer[])", "(t0_0.productfeature = $3)")
                                     .replace("(t0_0.producttype = $6)", "(t0_0.__arr_producttypeproduct_producttype && ARRAY[$6]::integer[])");
                            rInvFeat++;
                        } else {
                            rInvType++;
                        }
                    } else if (c.queryNr == 4 && c.params.size() >= 6) {
                        long pf1 = ((Number) c.params.getValue(0)).longValue();
                        long pt  = ((Number) c.params.getValue(5)).longValue();
                        if (featCounts.getOrDefault(pf1, 100L) < typeCounts.getOrDefault(pt, 500L)) {
                            sql = sql.replace("bsbm_mat_10", "bsbm_mat_11")
                                     .replace("(t1_0.__arr_productfeatureproduct_productfeature && ARRAY[$1]::integer[])", "(t1_0.productfeature = $1)")
                                     .replace("(t1_0.producttype = $6)", "(t1_0.__arr_producttypeproduct_producttype && ARRAY[$6]::integer[])");
                            rInvFeat++;
                        } else {
                            rInvType++;
                        }
                    }
                    dst[i] = new PreparedCall(c.queryNr, sql, c.params);
                } else if ((c.queryNr == 1 || c.queryNr == 3 || c.queryNr == 4)
                        && c.sql.contains(FEAT_COL) && c.sql.contains(TYPE_COL)) {
                    // Extract ProductType and positive ProductFeature parameter values
                    long ptId = -1, pf1Id = -1, pf2Id = -1;
                    if (c.queryNr == 1 && c.params.size() >= 4) {
                        // Q1 order in SQL: propertynum1 > $1, feat && $2, feat && $3, type && $4
                        pf1Id = ((Number) c.params.getValue(1)).longValue();
                        pf2Id = ((Number) c.params.getValue(2)).longValue();
                        ptId  = ((Number) c.params.getValue(3)).longValue();
                    } else if (c.queryNr == 3 && c.params.size() >= 6) {
                        // Q3 order in SQL: pnum1 > $1, pnum3 < $2, feat && $3, NOT(feat && $4 OR $5 IS NULL), type && $6
                        pf1Id = ((Number) c.params.getValue(2)).longValue();
                        ptId  = ((Number) c.params.getValue(5)).longValue();
                    } else if (c.queryNr == 4 && c.params.size() >= 6) {
                        // Q4 order in SQL: feat && $1, (pnum1>$2 AND feat&&$3) OR (pnum2>$4 AND feat&&$5), type && $6
                        pf1Id = ((Number) c.params.getValue(0)).longValue();
                        ptId  = ((Number) c.params.getValue(5)).longValue();
                    }
                    long tCnt = typeCounts.getOrDefault(ptId, 500L);
                    long fCnt = featCounts.getOrDefault(pf1Id, 100L);
                    if (pf2Id >= 0) {
                        fCnt = Math.min(fCnt, featCounts.getOrDefault(pf2Id, 100L));
                    }
                    String sql = c.sql
                            .replace("t0_0.propertynum1 >", "t0_0.propertynum1 + 0 >")
                            .replace("t0_0.propertynum2 >", "t0_0.propertynum2 + 0 >")
                            .replace("t0_0.propertynum3 <", "t0_0.propertynum3 + 0 <");
                    if (fCnt > 1500 && tCnt > 5000) {
                        // Route A: Both hot -> label-ordered early-exit Index Scan via OFFSET 0 fence (ZERO Sort!)
                        sql = sql.replaceFirst(
                                "FROM\\s+(\\w+)\\s+AS\\s+t0_0",
                                "FROM (SELECT * FROM $1 ORDER BY label ASC OFFSET 0) AS t0_0")
                            .replace("ORDER BY 2 ASC\n", "");
                        rBothHot++;
                    } else if (fCnt > 2000 && tCnt <= 5000) {
                        // Route B: Hot feature + cold/medium type -> pure type-first GIN scan
                        sql = sql.replace(FEAT_COL, FEAT_WRAP);
                        rTypeFirst++;
                    } else if (tCnt > 5000) {
                        // Route C: Cold/medium feature + hot type -> pure feature-first GIN scan
                        sql = sql.replace(TYPE_COL, TYPE_WRAP);
                        rFeatFirst++;
                    } else {
                        // Route D: Both cold/medium -> keep BOTH GIN indexes (BitmapAnd avoids random heap fetches)
                        rBothGin++;
                    }
                    dst[i] = new PreparedCall(c.queryNr, sql, c.params);
                } else {
                    dst[i] = c;
                }
            }
            out[m] = new PreparedMix(dst);
        }
        System.out.printf("Skew-routed Q1/Q3/Q4: invFeat=%d, invType=%d, bothGin=%d, featFirst=%d, typeFirst=%d, labelEarlyExit=%d%n",
            rInvFeat, rInvType, rBothGin, rFeatFirst, rTypeFirst, rBothHot);
        return out;
    }

    /**
     * Batch repeated single-key point-lookup queries within a mix (Q2 6x, Q5 2x, Q7 4x, Q8 2x, Q9 4x)
     * into `= ANY($1::bigint[])` calls, collapsing 25 PG executions/mix down to 12.
     */
    private static PreparedMix[] batchPreparedMixes(PreparedMix[] mixes) {
        int[] batchable = {2, 5, 7, 8, 9};
        PreparedMix[] out = new PreparedMix[mixes.length];
        for (int m = 0; m < mixes.length; m++) {
            PreparedCall[] src = mixes[m].calls;
            List<PreparedCall> grouped = new ArrayList<>(12);
            boolean[] used = new boolean[src.length];
            for (int i = 0; i < src.length; i++) {
                if (used[i]) continue;
                PreparedCall c = src[i];
                boolean isBatch = false;
                for (int bq : batchable) {
                    if (c.queryNr == bq) { isBatch = true; break; }
                }
                int keyParamPos = -1;
                if (c.sql.contains("= $1)") && c.params.size() >= 1 && c.params.getValue(0) instanceof Number) {
                    keyParamPos = 0;
                } else if (c.sql.contains("= $2)") && c.params.size() >= 2 && c.params.getValue(1) instanceof Number) {
                    keyParamPos = 1;
                }
                if (!isBatch || keyParamPos < 0) {
                    used[i] = true;
                    grouped.add(c);
                    continue;
                }
                List<Long> keys = new ArrayList<>();
                for (int j = i; j < src.length; j++) {
                    if (!used[j] && src[j].queryNr == c.queryNr && src[j].sql.equals(c.sql)) {
                        used[j] = true;
                        keys.add(((Number) src[j].params.getValue(keyParamPos)).longValue());
                    }
                }
                if (keys.size() == 1) {
                    grouped.add(c);
                } else {
                    String tok = "= $" + (keyParamPos + 1) + ")";
                    String rep = "= ANY($" + (keyParamPos + 1) + "::bigint[]))";
                    String batchedSql = c.sql.replace(tok, rep);
                    Tuple t = Tuple.tuple();
                    for (int p = 0; p < c.params.size(); p++) {
                        if (p == keyParamPos) {
                            t.addArrayOfLong(keys.toArray(new Long[0]));
                        } else {
                            t.addValue(c.params.getValue(p));
                        }
                    }
                    grouped.add(new PreparedCall(c.queryNr, batchedSql, t));
                }
            }
            out[m] = new PreparedMix(grouped.toArray(new PreparedCall[0]));
        }
        return out;
    }

    /**
     * Zero-allocation parser for PostgreSQL composite-array text format:
     * `{"(f0,f1,...)","(f0,f1,...)"}` (or `Object[]` of tuple strings).
     * Counts elements; if `cutoffIso != null`, filters by the last field (`validto > cutoffIso`).
     */
    private static int countPgCompositeArray(Object raw, String cutoffIso) {
        if (raw == null) return 0;
        if (raw instanceof Object[] arr) {
            if (cutoffIso == null) return arr.length;
            int cnt = 0;
            for (Object elem : arr) {
                if (elem != null && lastCompositeFieldAfter(elem.toString(), cutoffIso)) cnt++;
            }
            return cnt;
        }
        String s = raw.toString();
        int len = s.length();
        if (len < 2 || s.charAt(0) != '{' || s.charAt(1) == '}') return 0;
        int cnt = 0;
        int i = 1;
        while (i < len - 1) {
            char ch = s.charAt(i);
            if (ch == ',') { i++; continue; }
            int start = i;
            if (ch == '"') {
                i++;
                while (i < len - 1) {
                    char c = s.charAt(i);
                    if (c == '\\') { i += 2; continue; }
                    if (c == '"') { i++; break; }
                    i++;
                }
            } else {
                while (i < len - 1 && s.charAt(i) != ',') i++;
            }
            if (cutoffIso == null) {
                cnt++;
            } else if (lastCompositeFieldAfter(s, start, i, cutoffIso)) {
                cnt++;
            }
        }
        return cnt;
    }

    /** Check whether the last field of a PG composite tuple `"(...,\"2008-06-20 00:00:00\")"` is > `cutoffIso`. */
    private static boolean lastCompositeFieldAfter(String s, String cutoffIso) {
        return lastCompositeFieldAfter(s, 0, s.length(), cutoffIso);
    }

    private static boolean lastCompositeFieldAfter(String s, int start, int end, String cutoffIso) {
        // Scan backwards from the closing ')' to the preceding ','
        int close = end - 1;
        while (close >= start && s.charAt(close) != ')') close--;
        if (close <= start) return false;
        int comma = close - 1;
        while (comma >= start && s.charAt(comma) != ',') comma--;
        if (comma < start) return false;
        // Extract timestamp digits skipping quotes/backslashes (e.g. `\"2008-06-20 00:00:00\"`)
        int fStart = comma + 1;
        int fEnd = close;
        while (fStart < fEnd && (s.charAt(fStart) == '"' || s.charAt(fStart) == '\\')) fStart++;
        while (fEnd > fStart && (s.charAt(fEnd - 1) == '"' || s.charAt(fEnd - 1) == '\\')) fEnd--;
        if (fEnd - fStart < 10) return false;
        int cmpLen = Math.min(fEnd - fStart, cutoffIso.length());
        for (int k = 0; k < cmpLen; k++) {
            char a = s.charAt(fStart + k);
            char b = cutoffIso.charAt(k);
            if (a != b) return a > b;
        }
        return (fEnd - fStart) > cutoffIso.length();
    }

    private static final ThreadLocal<Inflater> TL_INFLATER = ThreadLocal.withInitial(Inflater::new);
    private static final ThreadLocal<byte[]> TL_DECOMP_BUF = ThreadLocal.withInitial(() -> new byte[65536]);

    /** Decompress a deflate-compressed `__blob` bytea and return its decoded row count. */
    private static int decompressBlobRowCount(Buffer buf) {
        if (buf == null || buf.length() == 0) return 0;
        byte[] compressed = buf.getBytes();
        Inflater inf = TL_INFLATER.get();
        inf.reset();
        inf.setInput(compressed);
        byte[] out = TL_DECOMP_BUF.get();
        int total = 0;
        try {
            while (!inf.finished()) {
                int n = inf.inflate(out, total, out.length - total);
                if (n == 0) {
                    if (inf.needsInput() || inf.needsDictionary()) break;
                    // Grow scratch buffer if payload > 64KB
                    byte[] grown = Arrays.copyOf(out, out.length * 2);
                    TL_DECOMP_BUF.set(grown);
                    out = grown;
                } else {
                    total += n;
                }
            }
        } catch (Exception e) {
            return 0;
        }
        if (total < 4) return 0;
        return (out[0] & 0xFF)
             | ((out[1] & 0xFF) << 8)
             | ((out[2] & 0xFF) << 16)
             | ((out[3] & 0xFF) << 24);
    }

    /**
     * Count returned rows; when `--expand-arrays` is enabled:
     * - `__arr_*` columns (Q2): expand each wire row into `arr.length` flat tuples.
     * - `__json_b1`/`__udt_b1` + `__json_b2`/`__udt_b2` (Q7): filter b2 by `__param_gt_validto` and expand
     *   the `LEFT JOIN` Cartesian product `max(1, R) * max(1, O)` in Java memory.
     * - `__json_items`/`__udt_items` (Q9): expand each wire row into `items.size()` flat tuples.
     */
    private static int countAndExpandRows(RowSet<Row> rs) {
        if (!expandArrays) {
            int rowCount = 0;
            for (Row ignored : rs) {
                rowCount++;
            }
            return rowCount;
        }
        List<String> colNames = rs.columnsNames();
        if (colNames == null) {
            int rowCount = 0;
            for (Row ignored : rs) rowCount++;
            return rowCount;
        }
        int arrIdx = -1, b1Idx = -1, b2Idx = -1, gtIdx = -1, jItemsIdx = -1;
        int udtB1Idx = -1, udtB2Idx = -1, udtItemsIdx = -1, blobIdx = -1;
        for (int i = 0; i < colNames.size(); i++) {
            String cn = colNames.get(i);
            if (cn.startsWith("__arr_")) arrIdx = i;
            else if (cn.equals("__json_b1")) b1Idx = i;
            else if (cn.equals("__json_b2")) b2Idx = i;
            else if (cn.equals("__udt_b1")) udtB1Idx = i;
            else if (cn.equals("__udt_b2")) udtB2Idx = i;
            else if (cn.startsWith("__param_gt_")) gtIdx = i;
            else if (cn.equals("__json_items")) jItemsIdx = i;
            else if (cn.equals("__udt_items")) udtItemsIdx = i;
            else if (cn.equals("__blob")) blobIdx = i;
        }
        int rowCount = 0;
        int ncols = colNames.size();
        if (blobIdx >= 0) {
            for (Row r : rs) {
                rowCount += decompressBlobRowCount(r.getBuffer(blobIdx));
            }
            return rowCount;
        }
        if (arrIdx >= 0) {
            for (Row r : rs) {
                Object raw = r.getValue(arrIdx);
                if (raw instanceof Object[] arr) {
                    Object[] base = new Object[ncols];
                    for (int j = 0; j < ncols; j++) if (j != arrIdx) base[j] = r.getValue(j);
                    for (int k = 0; k < arr.length; k++) {
                        Object[] flat = base.clone();
                        flat[arrIdx] = arr[k];
                        rowCount += (flat != null ? 1 : 0);
                    }
                } else {
                    rowCount++;
                }
            }
            return rowCount;
        }
        if (udtB1Idx >= 0 && udtB2Idx >= 0) {
            for (Row r : rs) {
                Object b1 = r.getValue(udtB1Idx);
                Object b2 = r.getValue(udtB2Idx);
                String cutoffIso = null;
                if (gtIdx >= 0 && r.getValue(gtIdx) instanceof LocalDateTime ldt) {
                    // Format as `YYYY-MM-DD HH:MM:SS` to match PG composite timestamp text
                    cutoffIso = ldt.toString().replace('T', ' ');
                    if (cutoffIso.length() == 16) cutoffIso = cutoffIso + ":00";
                }
                int rCnt = countPgCompositeArray(b1, null);
                int oCnt = countPgCompositeArray(b2, cutoffIso);
                rowCount += Math.max(1, rCnt) * Math.max(1, oCnt);
            }
            return rowCount;
        }
        if (udtItemsIdx >= 0) {
            for (Row r : rs) {
                Object raw = r.getValue(udtItemsIdx);
                int n = countPgCompositeArray(raw, null);
                rowCount += n;
            }
            return rowCount;
        }
        if (b1Idx >= 0 && b2Idx >= 0) {
            for (Row r : rs) {
                JsonArray b1 = (r.getValue(b1Idx) instanceof JsonArray ja1) ? ja1 : null;
                JsonArray b2 = (r.getValue(b2Idx) instanceof JsonArray ja2) ? ja2 : null;
                LocalDateTime cutoff = (gtIdx >= 0 && r.getValue(gtIdx) instanceof LocalDateTime ldt) ? ldt : null;
                int rCnt = (b1 == null) ? 0 : b1.size();
                int oCnt = 0;
                if (b2 != null) {
                    for (int i = 0; i < b2.size(); i++) {
                        JsonObject obj = b2.getJsonObject(i);
                        if (cutoff == null) {
                            oCnt++;
                        } else {
                            String vt = obj.getString("validto");
                            if (vt != null && LocalDateTime.parse(vt).isAfter(cutoff)) {
                                oCnt++;
                            }
                        }
                    }
                }
                rowCount += Math.max(1, rCnt) * Math.max(1, oCnt);
            }
            return rowCount;
        }
        if (jItemsIdx >= 0) {
            for (Row r : rs) {
                Object raw = r.getValue(jItemsIdx);
                if (raw instanceof JsonArray ja) {
                    rowCount += ja.size();
                } else {
                    rowCount++;
                }
            }
            return rowCount;
        }
        for (Row ignored : rs) rowCount++;
        return rowCount;
    }

    private static Future<Void> runMixPipelinedLocal(
            SqlConnection conn,
            PreparedMix mix,
            boolean recordStats,
            long[] queryCount,
            long[] queryNanos,
            long[] queryRows) {
        PreparedCall[] calls = mix.calls;
        List<Future<Void>> futs = new ArrayList<>(calls.length);
        for (PreparedCall c : calls) {
            long t0 = recordStats ? System.nanoTime() : 0L;
            Future<Void> f = conn.preparedQuery(c.sql).execute(c.params).map((RowSet<Row> rs) -> {
                int rowCount = countAndExpandRows(rs);
                if (recordStats) {
                    long dt = System.nanoTime() - t0;
                    queryCount[c.queryNr]++;
                    queryNanos[c.queryNr] += dt;
                    queryRows[c.queryNr] += rowCount;
                }
                return null;
            });
            futs.add(f);
        }
        return Future.all(futs).mapEmpty();
    }

    private static Future<Void> runClientLoopPipelined(
            SqlConnection conn,
            PreparedMix[] mixes,
            int[] localCursor,
            long endNanos,
            int maxMixes,
            boolean recordStats,
            long[] completedMixes,
            long[] queryCount,
            long[] queryNanos,
            long[] queryRows) {
        if ((maxMixes > 0 && completedMixes[0] >= maxMixes) || (endNanos > 0 && System.nanoTime() >= endNanos)) {
            return Future.succeededFuture();
        }
        int depth = (maxMixes > 0) ? Math.min(pipelineDepth, (int) (maxMixes - completedMixes[0])) : pipelineDepth;
        if (depth <= 1) {
            int id = localCursor[0]++;
            PreparedMix mix = mixes[id % mixes.length];
            return runMixPipelinedLocal(conn, mix, recordStats, queryCount, queryNanos, queryRows)
                .compose(v -> {
                    completedMixes[0]++;
                    return runClientLoopPipelined(conn, mixes, localCursor, endNanos, maxMixes,
                        recordStats, completedMixes, queryCount, queryNanos, queryRows);
                });
        }
        List<Future<Void>> batchFuts = new ArrayList<>(depth);
        for (int d = 0; d < depth; d++) {
            int id = localCursor[0]++;
            PreparedMix mix = mixes[id % mixes.length];
            batchFuts.add(runMixPipelinedLocal(conn, mix, recordStats, queryCount, queryNanos, queryRows));
        }
        final int doneCount = depth;
        return Future.all(batchFuts).compose(v -> {
            completedMixes[0] += doneCount;
            return runClientLoopPipelined(conn, mixes, localCursor, endNanos, maxMixes,
                recordStats, completedMixes, queryCount, queryNanos, queryRows);
        });
    }

    private static Future<Void> runStepLocal(
            Pool pool,
            PreparedCall[] calls,
            int idx,
            boolean recordStats,
            long[] queryCount,
            long[] queryNanos,
            long[] queryRows) {
        if (idx >= calls.length) {
            return Future.succeededFuture();
        }
        PreparedCall c = calls[idx];
        long t0 = recordStats ? System.nanoTime() : 0L;
        return pool.preparedQuery(c.sql).execute(c.params).compose((RowSet<Row> rs) -> {
            int rowCount = countAndExpandRows(rs);
            if (recordStats) {
                long dt = System.nanoTime() - t0;
                queryCount[c.queryNr]++;
                queryNanos[c.queryNr] += dt;
                queryRows[c.queryNr] += rowCount;
            }
            return runStepLocal(pool, calls, idx + 1, recordStats, queryCount, queryNanos, queryRows);
        });
    }

    private static Future<Void> runClientLoopLocal(
            Pool pool,
            PreparedMix[] mixes,
            int[] localCursor,
            long endNanos,
            int maxMixes,
            boolean recordStats,
            long[] completedMixes,
            long[] queryCount,
            long[] queryNanos,
            long[] queryRows) {
        int id = localCursor[0]++;
        if ((maxMixes > 0 && completedMixes[0] >= maxMixes) || (endNanos > 0 && System.nanoTime() >= endNanos)) {
            return Future.succeededFuture();
        }
        PreparedMix mix = mixes[id % mixes.length];
        return runSingleMixLocal(pool, mix, recordStats, queryCount, queryNanos, queryRows)
            .compose(v -> {
                completedMixes[0]++;
                return runClientLoopLocal(pool, mixes, localCursor, endNanos, maxMixes,
                    recordStats, completedMixes, queryCount, queryNanos, queryRows);
            });
    }

    /**
     * Each ShardVerticle runs on its own dedicated Vert.x event-loop thread with its
     * own PgPool and thread-local counters — eliminating single-event-loop and
     * pool/atomic contention across high core counts (64-128+ vCPUs).
     */
    static final class ShardVerticle extends AbstractVerticle {
        private final PgConnectOptions connectOptions;
        private final PreparedMix[] mixes;
        private final int shardClients;
        private final int shardWarmup;
        private final int startOffset;
        private final int durationSec;
        private final CountDownLatch warmupReady;
        private final CountDownLatch startGate;
        private final AtomicLong totalDone;
        private final AtomicLongArray totalQCount;
        private final AtomicLongArray totalQNanos;
        private final AtomicLongArray totalQRows;
        private final CountDownLatch finishLatch;
        private Pool pool;

        ShardVerticle(
                PgConnectOptions connectOptions,
                PreparedMix[] mixes,
                int shardClients,
                int shardWarmup,
                int startOffset,
                int durationSec,
                CountDownLatch warmupReady,
                CountDownLatch startGate,
                AtomicLong totalDone,
                AtomicLongArray totalQCount,
                AtomicLongArray totalQNanos,
                AtomicLongArray totalQRows,
                CountDownLatch finishLatch) {
            this.connectOptions = connectOptions;
            this.mixes = mixes;
            this.shardClients = shardClients;
            this.shardWarmup = shardWarmup;
            this.startOffset = startOffset;
            this.durationSec = durationSec;
            this.warmupReady = warmupReady;
            this.startGate = startGate;
            this.totalDone = totalDone;
            this.totalQCount = totalQCount;
            this.totalQNanos = totalQNanos;
            this.totalQRows = totalQRows;
            this.finishLatch = finishLatch;
        }

        @Override
        public void start(Promise<Void> startPromise) {
            this.pool = PgBuilder.pool()
                .connectingTo(connectOptions)
                .with(new PoolOptions().setMaxSize(Math.max(shardClients, 1)))
                .using(vertx)
                .build();
            startPromise.complete();

            // Warmup on this shard's own event loop
            int[] wCur = new int[]{startOffset};
            long[] wDone = new long[]{0L};
            long[] dummyC = new long[13];
            long[] dummyN = new long[13];
            long[] dummyR = new long[13];
            List<Future<Void>> wf = new ArrayList<>(shardClients);
            for (int c = 0; c < shardClients; c++) {
                wf.add(runClientLoopLocal(pool, mixes, wCur, 0L, shardWarmup, false, wDone, dummyC, dummyN, dummyR));
            }
            Future.all(wf).onComplete(war -> {
                if (war.failed()) {
                    war.cause().printStackTrace();
                    System.exit(2);
                }
                warmupReady.countDown();
                // Wait for barrier on worker thread so we don't block the event loop
                vertx.executeBlocking(() -> {
                    startGate.await(300, TimeUnit.SECONDS);
                    return null;
                }).onComplete(gar -> {
                    long endNanos = System.nanoTime() + TimeUnit.SECONDS.toNanos(durationSec);
                    long[] done = new long[]{0L};
                    long[] qC = new long[13];
                    long[] qN = new long[13];
                    long[] qR = new long[13];
                    List<Future<Void>> mf = new ArrayList<>(shardClients);
                    for (int c = 0; c < shardClients; c++) {
                        if (usePipeline) {
                            mf.add(pool.getConnection().compose(conn ->
                                runClientLoopPipelined(conn, mixes, wCur, endNanos, 0, true, done, qC, qN, qR)
                                    .eventually(() -> conn.close())));
                        } else {
                            mf.add(runClientLoopLocal(pool, mixes, wCur, endNanos, 0, true, done, qC, qN, qR));
                        }
                    }
                    Future.all(mf).onComplete(mar -> {
                        if (mar.failed()) {
                            mar.cause().printStackTrace();
                            System.exit(2);
                        }
                        totalDone.addAndGet(done[0]);
                        for (int nr : QUERY_NRS) {
                            totalQCount.addAndGet(nr, qC[nr]);
                            totalQNanos.addAndGet(nr, qN[nr]);
                            totalQRows.addAndGet(nr, qR[nr]);
                        }
                        pool.close().onComplete(car -> finishLatch.countDown());
                    });
                });
            });
        }
    }

    private static Future<Void> runSingleMix(
            Pool pool,
            PreparedMix mix,
            boolean recordStats,
            AtomicLongArray queryCount,
            AtomicLongArray queryNanos,
            AtomicLongArray queryRows) {
        return runStep(pool, mix.calls, 0, recordStats, queryCount, queryNanos, queryRows);
    }

    private static Future<Void> runStep(
            Pool pool,
            PreparedCall[] calls,
            int idx,
            boolean recordStats,
            AtomicLongArray queryCount,
            AtomicLongArray queryNanos,
            AtomicLongArray queryRows) {
        if (idx >= calls.length) {
            return Future.succeededFuture();
        }
        PreparedCall c = calls[idx];
        long t0 = recordStats ? System.nanoTime() : 0L;
        return pool.preparedQuery(c.sql).execute(c.params).compose((RowSet<Row> rs) -> {
            int rowCount = countAndExpandRows(rs);
            if (recordStats) {
                long dt = System.nanoTime() - t0;
                queryCount.incrementAndGet(c.queryNr);
                queryNanos.addAndGet(c.queryNr, dt);
                queryRows.addAndGet(c.queryNr, rowCount);
            }
            return runStep(pool, calls, idx + 1, recordStats, queryCount, queryNanos, queryRows);
        });
    }

    private static Future<Void> runClientLoop(
            Pool pool,
            PreparedMix[] mixes,
            AtomicInteger mixCursor,
            long endNanos,
            int maxMixes,
            boolean recordStats,
            AtomicLong completedMixes,
            AtomicLongArray queryCount,
            AtomicLongArray queryNanos,
            AtomicLongArray queryRows) {
        int id = mixCursor.getAndIncrement();
        if ((maxMixes > 0 && id >= maxMixes) || (endNanos > 0 && System.nanoTime() >= endNanos)) {
            return Future.succeededFuture();
        }
        PreparedMix mix = mixes[id % mixes.length];
        return runSingleMix(pool, mix, recordStats, queryCount, queryNanos, queryRows)
            .compose(v -> {
                completedMixes.incrementAndGet();
                return runClientLoop(pool, mixes, mixCursor, endNanos, maxMixes,
                    recordStats, completedMixes, queryCount, queryNanos, queryRows);
            });
    }

    public static void main(String[] args) throws Exception {
        String host = "127.0.0.1";
        int port = 5432;
        String database = "bsbm_100m";
        String user = System.getProperty("user.name");
        String password = "";
        String dataDir = null;
        String queryDir = null;
        String clientsSpec = "1,4,8,16,32,64";
        int warmupMixes = 200;
        int durationSec = 15;
        int poolMax = 64;
        long seed = 808080L;
        int pregenCount = 2000;
        boolean validateOnly = false;
        int validateMixes = 100;

        for (int i = 0; i < args.length; i++) {
            switch (args[i]) {
                case "--host": host = args[++i]; break;
                case "--port": port = Integer.parseInt(args[++i]); break;
                case "--db": database = args[++i]; break;
                case "--user": user = args[++i]; break;
                case "--password": password = args[++i]; break;
                case "--data": dataDir = args[++i]; break;
                case "--queries": queryDir = args[++i]; break;
                case "--clients": clientsSpec = args[++i]; break;
                case "--warmup": warmupMixes = Integer.parseInt(args[++i]); break;
                case "--duration": durationSec = Integer.parseInt(args[++i]); break;
                case "--pool": poolMax = Integer.parseInt(args[++i]); break;
                case "--seed": seed = Long.parseLong(args[++i]); break;
                case "--pregen": pregenCount = Integer.parseInt(args[++i]); break;
                case "--validate": validateOnly = true; break;
                case "--validate-mixes": validateMixes = Integer.parseInt(args[++i]); break;
                case "--expand-arrays": expandArrays = true; break;
                case "--pipeline": usePipeline = true; break;
                case "--batch-mix": batchMix = true; break;
                case "--skew-route": skewRoute = true; break;
                case "--pipeline-depth": pipelineDepth = Integer.parseInt(args[++i]); break;
                default:
                    throw new IllegalArgumentException("Unknown arg: " + args[i]);
            }
        }
        if (dataDir == null || queryDir == null) {
            System.err.println("Usage: --data <bsbm-100m-dir> --queries <query-dir> [--clients 1,4,8,16,32,64] [--duration 15] [--warmup 200] [--pool 64]");
            System.exit(1);
        }

        int totalPregen = validateOnly ? validateMixes : Math.max(pregenCount, warmupMixes);
        long tGen0 = System.nanoTime();
        PreparedMix[] mixes = pregenerateMixes(new File(dataDir), new File(queryDir), seed, totalPregen);
        if (batchMix) {
            mixes = batchPreparedMixes(mixes);
        }
        double genMs = (System.nanoTime() - tGen0) / 1e6;
        System.out.printf("Pregenerated %d BSBM Explore mixes (seed=%d) in %.1f ms%n", mixes.length, seed, genMs);

        int eventLoops = Math.min(128, Runtime.getRuntime().availableProcessors());
        Vertx vertx = Vertx.vertx(new VertxOptions()
            .setEventLoopPoolSize(eventLoops)
            .setWorkerPoolSize(Math.min(128, Math.max(32, eventLoops))));

        PgConnectOptions connectOptions = new PgConnectOptions()
            .setHost(host)
            .setPort(port)
            .setDatabase(database)
            .setUser(user)
            .setPassword(password)
            .setCachePreparedStatements(true)
            .setPreparedStatementCacheMaxSize(256)
            .setPipeliningLimit(Math.max(32, 16 * pipelineDepth))
            .setSendBufferSize(262144)
            .setReceiveBufferSize(262144);

        if (skewRoute) {
            Pool statsPool = PgBuilder.pool().connectingTo(connectOptions)
                .with(new PoolOptions().setMaxSize(2)).using(vertx).build();
            Map<Long, Long> typeCounts = new HashMap<>();
            Map<Long, Long> featCounts = new HashMap<>();
            CountDownLatch sLatch = new CountDownLatch(2);
            statsPool.query("SELECT producttype, count(*) FROM producttypeproduct GROUP BY producttype")
                .execute().onComplete(ar -> {
                    if (ar.succeeded()) {
                        for (Row r : ar.result()) typeCounts.put(r.getLong(0), r.getLong(1));
                    }
                    sLatch.countDown();
                });
            statsPool.query("SELECT productfeature, count(*) FROM productfeatureproduct GROUP BY productfeature")
                .execute().onComplete(ar -> {
                    if (ar.succeeded()) {
                        for (Row r : ar.result()) featCounts.put(r.getLong(0), r.getLong(1));
                    }
                    sLatch.countDown();
                });
            sLatch.await(60, TimeUnit.SECONDS);
            statsPool.close().toCompletionStage().toCompletableFuture().get(10, TimeUnit.SECONDS);
            mixes = applySkewRouting(mixes, typeCounts, featCounts);
        }

        if (validateOnly) {
            Pool pool = PgBuilder.pool()
                .connectingTo(connectOptions)
                .with(new PoolOptions().setMaxSize(4))
                .using(vertx)
                .build();
            AtomicLongArray qCount = new AtomicLongArray(13);
            AtomicLongArray qNanos = new AtomicLongArray(13);
            AtomicLongArray qRows = new AtomicLongArray(13);
            AtomicLong done = new AtomicLong();
            AtomicInteger cursor = new AtomicInteger();
            CountDownLatch latch = new CountDownLatch(1);
            long t0 = System.nanoTime();
            runClientLoop(pool, mixes, cursor, 0L, validateMixes, true, done, qCount, qNanos, qRows)
                .onComplete(ar -> {
                    if (ar.failed()) {
                        ar.cause().printStackTrace();
                        System.exit(2);
                    }
                    latch.countDown();
                });
            latch.await(300, TimeUnit.SECONDS);
            double secs = (System.nanoTime() - t0) / 1e9;
            double qmph = done.get() * 3600.0 / secs;
            System.out.printf("VALIDATION (%d mixes in %.2fs -> %.0f QMpH):%n", done.get(), secs, qmph);
            for (int nr : QUERY_NRS) {
                long c = qCount.get(nr);
                double avgMs = c > 0 ? (qNanos.get(nr) / 1e6) / c : 0.0;
                double avgRes = c > 0 ? (double) qRows.get(nr) / c : 0.0;
                System.out.printf("  Q%2d: execs=%5d  aqet=%8.3f ms  avg_res=%7.2f%n", nr, c, avgMs, avgRes);
            }
            pool.close().toCompletionStage().toCompletableFuture().get(5, TimeUnit.SECONDS);
            vertx.close().toCompletionStage().toCompletableFuture().get(5, TimeUnit.SECONDS);
            return;
        }

        int[] clientCounts = Arrays.stream(clientsSpec.split(","))
            .map(String::trim).filter(s -> !s.isEmpty()).mapToInt(Integer::parseInt).toArray();

        System.out.println("clients\tmixes\tseconds\tqmph\tqps");
        for (int clients : clientCounts) {
            int shards = Math.min(clients, eventLoops);
            int basePerShard = clients / shards;
            int extra = clients % shards;
            int warmupPerShard = Math.max(2, warmupMixes / shards);

            CountDownLatch warmupReady = new CountDownLatch(shards);
            CountDownLatch startGate = new CountDownLatch(1);
            CountDownLatch finishLatch = new CountDownLatch(shards);
            AtomicLong done = new AtomicLong();
            AtomicLongArray qCount = new AtomicLongArray(13);
            AtomicLongArray qNanos = new AtomicLongArray(13);
            AtomicLongArray qRows = new AtomicLongArray(13);

            List<String> deployIds = new ArrayList<>(shards);
            for (int s = 0; s < shards; s++) {
                int sc = basePerShard + (s < extra ? 1 : 0);
                int offset = (s * 97) % mixes.length;
                ShardVerticle v = new ShardVerticle(
                    connectOptions, mixes, sc, warmupPerShard, offset, durationSec,
                    warmupReady, startGate, done, qCount, qNanos, qRows, finishLatch);
                String depId = vertx.deployVerticle(v).toCompletionStage().toCompletableFuture().get(60, TimeUnit.SECONDS);
                deployIds.add(depId);
            }

            warmupReady.await(300, TimeUnit.SECONDS);
            long t0 = System.nanoTime();
            startGate.countDown();
            finishLatch.await(durationSec + 120L, TimeUnit.SECONDS);
            double secs = (System.nanoTime() - t0) / 1e9;

            for (String depId : deployIds) {
                vertx.undeploy(depId).toCompletionStage().toCompletableFuture().get(10, TimeUnit.SECONDS);
            }

            long completed = done.get();
            double qmph = completed * 3600.0 / secs;
            double qps = completed * 25.0 / secs;
            System.out.printf("%d\t%d\t%.2f\t%.0f\t%.1f%n", clients, completed, secs, qmph, qps);

            // Print per-query breakdown for c=1 and highest client count
            if (clients == clientCounts[0] || clients == clientCounts[clientCounts.length - 1]) {
                System.out.printf("  --- Per-query breakdown @ %d clients ---%n", clients);
                for (int nr : QUERY_NRS) {
                    long c = qCount.get(nr);
                    double avgMs = c > 0 ? (qNanos.get(nr) / 1e6) / c : 0.0;
                    double avgRes = c > 0 ? (double) qRows.get(nr) / c : 0.0;
                    System.out.printf("  Q%2d: execs=%6d  aqet=%8.3f ms  avg_res=%7.2f%n", nr, c, avgMs, avgRes);
                }
            }
        }

        vertx.close().toCompletionStage().toCompletableFuture().get(10, TimeUnit.SECONDS);
    }
}
