package com.orchiddb.flink.cypher;

import java.util.Arrays;
import org.apache.flink.table.functions.ScalarFunction;

/** openCypher 0-based and negative list slicing: list[start..end]. */
public class CypherSlice extends ScalarFunction {
    private static int clamp(Long idx, int len, int defVal) {
        if (idx == null) return defVal;
        long v = idx < 0 ? len + idx : idx;
        if (v < 0) return 0;
        if (v > len) return len;
        return (int) v;
    }

    public String[] eval(String[] arr, Long start, Long end) {
        if (arr == null) return null;
        int s = clamp(start, arr.length, 0);
        int e = clamp(end, arr.length, arr.length);
        return s >= e ? new String[0] : Arrays.copyOfRange(arr, s, e);
    }

    public Long[] eval(Long[] arr, Long start, Long end) {
        if (arr == null) return null;
        int s = clamp(start, arr.length, 0);
        int e = clamp(end, arr.length, arr.length);
        return s >= e ? new Long[0] : Arrays.copyOfRange(arr, s, e);
    }
}
