package com.orchiddb.flink.cypher;

import java.util.ArrayList;
import java.util.List;
import org.apache.flink.table.functions.ScalarFunction;

/** openCypher inclusive integer range(start, end[, step]). */
public class CypherRange extends ScalarFunction {
    public Long[] eval(Long start, Long end) {
        return eval(start, end, 1L);
    }

    public Long[] eval(Long start, Long end, Long step) {
        if (start == null || end == null || step == null || step == 0L) return null;
        List<Long> out = new ArrayList<>();
        if (step > 0) {
            for (long v = start; v <= end; v += step) out.add(v);
        } else {
            for (long v = start; v >= end; v += step) out.add(v);
        }
        return out.toArray(new Long[0]);
    }
}
