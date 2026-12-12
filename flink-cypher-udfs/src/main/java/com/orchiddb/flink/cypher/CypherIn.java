package com.orchiddb.flink.cypher;

import java.util.Objects;
import org.apache.flink.table.functions.ScalarFunction;

/** openCypher 3-valued NULL list membership: x IN list. */
public class CypherIn extends ScalarFunction {
    public Boolean eval(Object val, Object[] arr) {
        if (arr == null) return null;
        if (arr.length == 0) return Boolean.FALSE;
        if (val == null) return null;
        boolean sawNull = false;
        for (Object elem : arr) {
            if (elem == null) {
                sawNull = true;
            } else if (Objects.equals(val, elem)) {
                return Boolean.TRUE;
            }
        }
        return sawNull ? null : Boolean.FALSE;
    }

    public Boolean eval(Long val, Long[] arr) {
        return eval((Object) val, (Object[]) arr);
    }

    public Boolean eval(String val, String[] arr) {
        return eval((Object) val, (Object[]) arr);
    }
}
