package com.orchiddb.flink.cypher;

import java.math.BigDecimal;
import java.math.RoundingMode;
import org.apache.flink.table.functions.ScalarFunction;

/** openCypher half-away-from-zero round(x[, precision]). */
public class CypherRound extends ScalarFunction {
    public Double eval(Double x) {
        if (x == null || x.isNaN() || x.isInfinite()) return x;
        return BigDecimal.valueOf(x).setScale(0, RoundingMode.HALF_UP).doubleValue();
    }

    public Double eval(Double x, Long precision) {
        if (x == null || precision == null || x.isNaN() || x.isInfinite()) return x;
        return BigDecimal.valueOf(x).setScale(precision.intValue(), RoundingMode.HALF_UP).doubleValue();
    }
}
