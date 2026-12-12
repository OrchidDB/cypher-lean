package com.orchiddb.flink.cypher;

import org.apache.flink.table.functions.ScalarFunction;

/** openCypher haversin(x) = (1 - cos(x)) / 2. */
public class CypherHaversin extends ScalarFunction {
    public Double eval(Double x) {
        if (x == null) return null;
        return (1.0 - Math.cos(x)) / 2.0;
    }
}
