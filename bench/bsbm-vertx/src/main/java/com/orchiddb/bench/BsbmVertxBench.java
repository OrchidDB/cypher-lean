package com.orchiddb.bench;

import benchmark.testdriver.Query;
import benchmark.testdriver.SQLParameterPool;
import io.vertx.core.AbstractVerticle;
import io.vertx.core.DeploymentOptions;
import io.vertx.core.Future;
import io.vertx.core.Promise;
import io.vertx.core.Vertx;
import io.vertx.core.VertxOptions;
import io.vertx.pgclient.PgBuilder;
import io.vertx.pgclient.PgConnectOptions;
import io.vertx.sqlclient.Pool;
import io.vertx.sqlclient.PoolOptions;
import io.vertx.sqlclient.Row;
import io.vertx.sqlclient.RowSet;
import io.vertx.sqlclient.Tuple;

import java.io.File;
import java.time.LocalDate;
import java.time.LocalDateTime;
import java.time.LocalTime;
import java.util.ArrayList;
import java.util.Arrays;
import java.util.List;
import java.util.concurrent.CountDownLatch;
import java.util.concurrent.TimeUnit;
import java.util.concurrent.atomic.AtomicInteger;
import java.util.concurrent.atomic.AtomicLong;
import java.util.concurrent.atomic.AtomicLongArray;
import java.util.regex.Matcher;
import java.util.regex.Pattern;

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
            int rowCount = 0;
            for (Row ignored : rs) {
                rowCount++;
            }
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
                        mf.add(runClientLoopLocal(pool, mixes, wCur, endNanos, 0, true, done, qC, qN, qR));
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
            int rowCount = 0;
            for (Row ignored : rs) {
                rowCount++;
            }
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
            .setPipeliningLimit(16);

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
