package com.orchiddb.flink.cypher;

import org.apache.flink.table.functions.ScalarFunction;

/** openCypher 0-based and negative list indexing: list[i] (returns null if out of bounds). */
public class CypherSubscript extends ScalarFunction {
    public String eval(String[] arr, Long idx) {
        if (arr == null || idx == null) return null;
        int i = (int) (idx < 0 ? arr.length + idx : idx);
        return (i >= 0 && i < arr.length) ? arr[i] : null;
    }

    public Long eval(Long[] arr, Long idx) {
        if (arr == null || idx == null) return null;
        int i = (int) (idx < 0 ? arr.length + idx : idx);
        return (i >= 0 && i < arr.length) ? arr[i] : null;
    }

    public Double eval(Double[] arr, Long idx) {
        if (arr == null || idx == null) return null;
        int i = (int) (idx < 0 ? arr.length + idx : idx);
        return (i >= 0 && i < arr.length) ? arr[i] : null;
    }
}
