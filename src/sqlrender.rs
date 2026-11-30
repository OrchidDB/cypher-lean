use datafusion::sql::{
    sqlparser::ast::{
        self, BinaryOperator, CaseWhen, Distinct, Expr, Function, FunctionArg, FunctionArgExpr,
        FunctionArgumentList, FunctionArguments, GroupByExpr, Ident, Join, JoinConstraint,
        JoinOperator, ObjectName, ObjectNamePart, Offset, OffsetRows, OrderByExpr, OrderByKind,
        OrderByOptions, Query, SelectItem, SetExpr, SetOperator, SetQuantifier, TableAlias,
        TableAliasColumnDef, TableFactor, TableWithJoins, UnaryOperator, Value, ValueWithSpan,
    },
    unparser::ast::{
        DerivedRelationBuilder, QueryBuilder, RelationBuilder, SelectBuilder, TableRelationBuilder,
        TableWithJoinsBuilder, UnnestRelationBuilder,
    },
};
use serde_json::Value as Json;

fn qident(name: &str) -> Ident {
    Ident::with_quote('"', name)
}

fn alias_name(lvl: usize, pos: usize) -> String {
    format!("t{lvl}_{pos}")
}

fn table_alias(name: &str, columns: &[&str]) -> TableAlias {
    TableAlias {
        explicit: true,
        name: qident(name),
        columns: columns
            .iter()
            .map(|c| TableAliasColumnDef {
                name: qident(c),
                data_type: None,
            })
            .collect(),
    }
}

fn num_expr(n: u64) -> Expr {
    Expr::Value(ValueWithSpan::from(Value::Number(n.to_string(), false)))
}

fn str_expr(s: &str) -> Expr {
    Expr::Value(ValueWithSpan::from(Value::SingleQuotedString(s.to_owned())))
}

fn fn_call(name: &str, args: Vec<Expr>, distinct: bool, filter: Option<Expr>) -> Expr {
    Expr::Function(Function {
        name: ObjectName(vec![ObjectNamePart::Identifier(Ident::new(name))]),
        uses_odbc_syntax: false,
        parameters: FunctionArguments::None,
        args: FunctionArguments::List(FunctionArgumentList {
            duplicate_treatment: distinct.then_some(ast::DuplicateTreatment::Distinct),
            args: args
                .into_iter()
                .map(|e| FunctionArg::Unnamed(FunctionArgExpr::Expr(e)))
                .collect(),
            clauses: vec![],
        }),
        filter: filter.map(Box::new),
        null_treatment: None,
        over: None,
        within_group: vec![],
    })
}

fn render_lit(v: &Json) -> Result<Expr, String> {
    if v.as_str() == Some("null") {
        return Ok(Expr::Value(ValueWithSpan::from(Value::Null)));
    }
    let obj = v.as_object().ok_or_else(|| format!("invalid lit: {v}"))?;
    if let Some(b) = obj.get("bool").and_then(|x| x["value"].as_bool()) {
        return Ok(Expr::Value(ValueWithSpan::from(Value::Boolean(b))));
    }
    if let Some(i) = obj.get("int").and_then(|x| x["value"].as_i64()) {
        return Ok(if i < 0 {
            Expr::UnaryOp {
                op: UnaryOperator::Minus,
                expr: Box::new(num_expr(i.unsigned_abs())),
            }
        } else {
            num_expr(i as u64)
        });
    }
    if let Some(bits) = obj.get("float").and_then(|x| x["bits"].as_u64()) {
        let f = f64::from_bits(bits);
        let cast_f64 = |s: &str| Expr::Cast {
            kind: ast::CastKind::DoubleColon,
            expr: Box::new(str_expr(s)),
            data_type: ast::DataType::DoublePrecision,
            array: false,
            format: None,
        };
        if f.is_nan() {
            return Ok(cast_f64("NaN"));
        }
        if f.is_infinite() {
            return Ok(cast_f64(if f.is_sign_positive() {
                "Infinity"
            } else {
                "-Infinity"
            }));
        }
        let mut s = f.to_string();
        if !s.contains('.') && !s.contains('e') && !s.contains('E') {
            s.push_str(".0");
        }
        return Ok(Expr::Cast {
            kind: ast::CastKind::DoubleColon,
            expr: Box::new(Expr::Value(ValueWithSpan::from(Value::Number(s, false)))),
            data_type: ast::DataType::DoublePrecision,
            array: false,
            format: None,
        });
    }
    if let Some(s) = obj.get("string").and_then(|x| x["value"].as_str()) {
        return Ok(str_expr(s));
    }
    Err(format!("unsupported SQL literal: {v}"))
}

fn render_expr(v: &Json, lvl: usize, mapping: &Json) -> Result<Expr, String> {
    if v.as_str() == Some("countStar") {
        return Ok(Expr::Function(Function {
            name: ObjectName(vec![ObjectNamePart::Identifier(Ident::new("COUNT"))]),
            uses_odbc_syntax: false,
            parameters: FunctionArguments::None,
            args: FunctionArguments::List(FunctionArgumentList {
                duplicate_treatment: None,
                args: vec![FunctionArg::Unnamed(FunctionArgExpr::Wildcard)],
                clauses: vec![],
            }),
            filter: None,
            null_treatment: None,
            over: None,
            within_group: vec![],
        }));
    }
    let obj = v.as_object().ok_or_else(|| format!("invalid SQL expr: {v}"))?;
    if let Some(c) = obj.get("col") {
        let l = c["lvl"].as_u64().ok_or("col.lvl")? as usize;
        let p = c["pos"].as_u64().ok_or("col.pos")? as usize;
        let col = c["column"].as_str().ok_or("col.column")?;
        return Ok(Expr::CompoundIdentifier(vec![
            qident(&alias_name(l, p)),
            qident(col),
        ]));
    }
    if let Some(lit) = obj.get("lit") {
        return render_lit(lit);
    }
    if let Some(member) = obj.get("arrayContains") {
        let ty = member["elementType"].as_str().ok_or("arrayContains.elementType")?;
        let ty = match ty {
            "bigint" | "numeric" | "boolean" | "text" | "date" | "timestamp" => ty,
            _ => return Err(format!("unsupported array membership element type: {ty}")),
        };
        let value = render_expr(&member["value"], lvl, mapping)?;
        let array = render_expr(&member["array"], lvl, mapping)?;
        let value = pg_expr(&format!("({value})::{ty}"))?;
        let array = pg_expr(&format!("({array})::{ty}[]"))?;
        let value = if ty == "text" {
            Expr::Collate {
                expr: Box::new(value),
                collation: ObjectName(vec![ObjectNamePart::Identifier(qident("C"))]),
            }
        } else {
            value
        };
        return Ok(Expr::Nested(Box::new(Expr::AnyOp {
            left: Box::new(value),
            compare_op: BinaryOperator::Eq,
            right: Box::new(array),
            is_some: false,
        })));
    }
    if let Some(c) = obj.get("cmp") {
        let op_str = c["op"].as_str().ok_or("cmp.op")?;
        let lhs = render_expr(&c["a"], lvl, mapping)?;
        let rhs = render_expr(&c["b"], lvl, mapping)?;
        if is_jsonb_expr(&c["a"]) || is_jsonb_expr(&c["b"]) {
            let sym = match op_str {
                "eq" => "=",
                "ne" => "<>",
                "lt" => "<",
                "le" => "<=",
                "gt" => ">",
                "ge" => ">=",
                other => return Err(format!("unknown cmp op: {other}")),
            };
            let a_sql = match &lhs {
                Expr::Value(ValueWithSpan { value: Value::SingleQuotedString(_) | Value::Null, .. }) => format!("({lhs})::TEXT"),
                _ => format!("({lhs})"),
            };
            let b_sql = match &rhs {
                Expr::Value(ValueWithSpan { value: Value::SingleQuotedString(_) | Value::Null, .. }) => format!("({rhs})::TEXT"),
                _ => format!("({rhs})"),
            };
            return pg_expr(&format!(
                "(SELECT CASE WHEN _a IS NULL OR _b IS NULL THEN NULL ELSE (to_jsonb(_a) {sym} to_jsonb(_b)) END \
                 FROM (SELECT {a_sql} AS _a, {b_sql} AS _b OFFSET 0) AS _jc)"
            ));
        }
        if is_array_expr(&c["a"]) || is_array_expr(&c["b"]) {
            return render_array_cmp(op_str, &lhs, &rhs);
        }
        let op = match op_str {
            "eq" => BinaryOperator::Eq,
            "ne" => BinaryOperator::NotEq,
            "lt" => BinaryOperator::Lt,
            "le" => BinaryOperator::LtEq,
            "gt" => BinaryOperator::Gt,
            "ge" => BinaryOperator::GtEq,
            other => return Err(format!("unknown cmp op: {other}")),
        };
        return Ok(Expr::Nested(Box::new(Expr::BinaryOp {
            left: Box::new(lhs),
            op,
            right: Box::new(rhs),
        })));
    }
    if let Some(a) = obj.get("arith") {
        let op_str = a["op"].as_str().ok_or("arith.op")?;
        let lhs = render_expr(&a["a"], lvl, mapping)?;
        let rhs = render_expr(&a["b"], lvl, mapping)?;
        if op_str == "add" {
            if is_text_expr(&a["a"]) || is_text_expr(&a["b"]) {
                return pg_expr(&format!("(({lhs})::TEXT || ({rhs})::TEXT)"));
            }
            if is_jsonb_expr(&a["a"]) || is_jsonb_expr(&a["b"]) {
                return pg_expr(&format!(
                    "(SELECT CASE WHEN _a IS NULL OR _b IS NULL THEN NULL \
                     WHEN jsonb_typeof(to_jsonb(_a)) = 'array' AND jsonb_typeof(to_jsonb(_b)) = 'array' THEN to_jsonb(_a) || to_jsonb(_b) \
                     WHEN jsonb_typeof(to_jsonb(_a)) = 'array' THEN to_jsonb(_a) || jsonb_build_array(to_jsonb(_b)) \
                     WHEN jsonb_typeof(to_jsonb(_b)) = 'array' THEN jsonb_build_array(to_jsonb(_a)) || to_jsonb(_b) \
                     ELSE to_jsonb(((_a)::TEXT)::NUMERIC + ((_b)::TEXT)::NUMERIC) END \
                     FROM (SELECT ({lhs}) AS _a, ({rhs}) AS _b OFFSET 0) AS _ja)"
                ));
            }
            if is_array_expr(&a["a"]) || is_array_expr(&a["b"]) {
                if is_array_expr(&a["a"]) && is_array_expr(&a["b"]) {
                    return pg_expr(&format!("(({lhs}) || ({rhs}))"));
                }
                return pg_expr(&format!(
                    "(SELECT CASE WHEN _a IS NULL OR _b IS NULL THEN NULL \
                     WHEN jsonb_typeof(to_jsonb(_a)) = 'array' AND jsonb_typeof(to_jsonb(_b)) = 'array' THEN to_jsonb(_a) || to_jsonb(_b) \
                     WHEN jsonb_typeof(to_jsonb(_a)) = 'array' THEN to_jsonb(_a) || jsonb_build_array(to_jsonb(_b)) \
                     ELSE jsonb_build_array(to_jsonb(_a)) || to_jsonb(_b) END \
                     FROM (SELECT ({lhs}) AS _a, ({rhs}) AS _b OFFSET 0) AS _ja)"
                ));
            }
        }
        if op_str == "mod" && (is_float_expr(&a["a"]) || is_float_expr(&a["b"])) {
            return pg_expr(&format!(
                "(MOD(({lhs})::NUMERIC, ({rhs})::NUMERIC))::DOUBLE PRECISION"
            ));
        }
        let op = match op_str {
            "add" => BinaryOperator::Plus,
            "sub" => BinaryOperator::Minus,
            "mul" => BinaryOperator::Multiply,
            "div" => BinaryOperator::Divide,
            "mod" => BinaryOperator::Modulo,
            "pow" => BinaryOperator::PGExp,
            other => return Err(format!("unknown arith op: {other}")),
        };
        return Ok(Expr::Nested(Box::new(Expr::BinaryOp {
            left: Box::new(lhs),
            op,
            right: Box::new(rhs),
        })));
    }
    if let Some(a) = obj.get("and") {
        return Ok(Expr::Nested(Box::new(Expr::BinaryOp {
            left: Box::new(render_expr(&a["a"], lvl, mapping)?),
            op: BinaryOperator::And,
            right: Box::new(render_expr(&a["b"], lvl, mapping)?),
        })));
    }
    if let Some(o) = obj.get("or") {
        return Ok(Expr::Nested(Box::new(Expr::BinaryOp {
            left: Box::new(render_expr(&o["a"], lvl, mapping)?),
            op: BinaryOperator::Or,
            right: Box::new(render_expr(&o["b"], lvl, mapping)?),
        })));
    }
    if let Some(n) = obj.get("not") {
        return Ok(Expr::Nested(Box::new(Expr::UnaryOp {
            op: UnaryOperator::Not,
            expr: Box::new(Expr::Nested(Box::new(render_expr(n, lvl, mapping)?))),
        })));
    }
    if let Some(e) = obj.get("isNull") {
        return Ok(Expr::Nested(Box::new(Expr::IsNull(Box::new(render_expr(
            e, lvl, mapping,
        )?)))));
    }
    if let Some(e) = obj.get("isNotNull") {
        return Ok(Expr::Nested(Box::new(Expr::IsNotNull(Box::new(render_expr(
            e, lvl, mapping,
        )?)))));
    }
    if let Some(c) = obj.get("case") {
        let arms = c["arms"].as_array().ok_or("case.arms")?;
        let mut conditions = Vec::with_capacity(arms.len());
        for arm in arms {
            let pair = arm.as_array().ok_or("case arm pair")?;
            conditions.push(CaseWhen {
                condition: render_expr(&pair[0], lvl, mapping)?,
                result: render_expr(&pair[1], lvl, mapping)?,
            });
        }
        let else_result = Some(Box::new(render_expr(&c["else"], lvl, mapping)?));
        return Ok(Expr::Case {
            case_token: ast::helpers::attached_token::AttachedToken::empty(),
            end_token: ast::helpers::attached_token::AttachedToken::empty(),
            operand: None,
            conditions,
            else_result,
        });
    }
    if let Some(xs) = obj.get("array").and_then(Json::as_array) {
        let elem = xs
            .iter()
            .map(|e| render_expr(e, lvl, mapping))
            .collect::<Result<Vec<_>, _>>()?;
        if array_needs_jsonb(xs) {
            let args_sql: Vec<String> = elem.iter().map(to_jsonb_sql).collect();
            return pg_expr(&format!("jsonb_build_array({})", args_sql.join(", ")));
        }
        let arr = Expr::Array(ast::Array {
            elem,
            named: true,
        });
        if xs.is_empty() {
            return Ok(Expr::Cast {
                kind: ast::CastKind::DoubleColon,
                expr: Box::new(arr),
                data_type: ast::DataType::Array(ast::ArrayElemTypeDef::SquareBracket(
                    Box::new(ast::DataType::Text),
                    None,
                )),
                array: false,
                format: None,
            });
        }
        return Ok(arr);
    }
    if let Some(e) = obj.get("size") {
        if e.get("lit").and_then(Json::as_str) == Some("null") {
            return pg_expr("NULL::BIGINT");
        }
        let inner = render_expr(e, lvl, mapping)?;
        if is_jsonb_expr(e) {
            return pg_expr(&format!(
                "(SELECT CASE WHEN _v IS NULL THEN NULL ELSE jsonb_array_length(to_jsonb(_v))::BIGINT END FROM (SELECT ({inner}) AS _v OFFSET 0) AS _sz)"
            ));
        }
        return Ok(fn_call("CARDINALITY", vec![inner], false, None));
    }
    if let Some(e) = obj.get("abs") {
        return Ok(fn_call("ABS", vec![render_expr(e, lvl, mapping)?], false, None));
    }
    if let Some(sp) = obj.get("strPred") {
        let a = render_expr(&sp["a"], lvl, mapping)?;
        let b = render_expr(&sp["b"], lvl, mapping)?;
        let op = sp["op"].as_str().ok_or("strPred.op")?;
        let unbox = |e: &Expr, name: &str| {
            let e_sql = match e {
                Expr::Value(ValueWithSpan { value: Value::SingleQuotedString(_) | Value::Null, .. }) => format!("({e})::TEXT"),
                _ => format!("({e})"),
            };
            format!(
                "CASE WHEN {name} IS NULL THEN NULL \
                 WHEN pg_typeof({name})::TEXT = 'jsonb' THEN \
                   CASE WHEN jsonb_typeof({name}::TEXT::JSONB) = 'string' THEN ({name}::TEXT::JSONB #>> '{{}}') ELSE NULL END \
                 ELSE {name}::TEXT END",
                name = name
            )
            .replace("__E__", &e_sql)
        };
        let a_in = match &a {
            Expr::Value(ValueWithSpan { value: Value::SingleQuotedString(_) | Value::Null, .. }) => format!("({a})::TEXT"),
            _ => format!("({a})"),
        };
        let b_in = match &b {
            Expr::Value(ValueWithSpan { value: Value::SingleQuotedString(_) | Value::Null, .. }) => format!("({b})::TEXT"),
            _ => format!("({b})"),
        };
        let sa = unbox(&a, "_a");
        let sb = unbox(&b, "_b");
        let pred = match op {
            "startsWith" => format!("STARTS_WITH(({sa}), ({sb}))"),
            "endsWith" => format!("(RIGHT(({sa}), CHAR_LENGTH(({sb}))) = ({sb}))"),
            "contains" => format!("(STRPOS(({sa}), ({sb})) > 0)"),
            other => return Err(format!("unknown strPred op: {other}")),
        };
        return pg_expr(&format!(
            "(SELECT {pred} FROM (SELECT {a_in} AS _a, {b_in} AS _b OFFSET 0) AS _sp)"
        ));
    }
    if let Some(f) = obj.get("fn") {
        let name = f["name"].as_str().ok_or("fn.name")?;
        let raw_args = f["args"].as_array().ok_or("fn.args")?;
        let args = raw_args
            .iter()
            .map(|e| render_expr(e, lvl, mapping))
            .collect::<Result<Vec<_>, _>>()?;
        let cast_ty = |e: Expr, ty: ast::DataType| Expr::Cast {
            kind: ast::CastKind::DoubleColon,
            expr: Box::new(Expr::Nested(Box::new(e))),
            data_type: ty,
            array: false,
            format: None,
        };
        let cast_int = |e: Expr| cast_ty(e, ast::DataType::Integer(None));
        let cast_bigint = |e: Expr| cast_ty(e, ast::DataType::BigInt(None));
        let cast_f64 = |e: Expr| cast_ty(e, ast::DataType::DoublePrecision);
        let cast_num = |e: Expr| cast_ty(e, ast::DataType::Numeric(ast::ExactNumberInfo::None));
        let cast_text = |e: Expr| cast_ty(e, ast::DataType::Text);
        return Ok(match (name, args.as_slice()) {
            ("pi", []) => fn_call("PI", vec![], false, None),
            ("e", []) => fn_call("EXP", vec![cast_f64(num_expr(1))], false, None),
            ("rand", []) => fn_call("RANDOM", vec![], false, None),
            ("tolower", [a]) => fn_call("LOWER", vec![a.clone()], false, None),
            ("toupper", [a]) => fn_call("UPPER", vec![a.clone()], false, None),
            ("trim", [a]) => fn_call("BTRIM", vec![a.clone()], false, None),
            ("ltrim", [a]) => fn_call("LTRIM", vec![a.clone()], false, None),
            ("rtrim", [a]) => fn_call("RTRIM", vec![a.clone()], false, None),
            ("reverse", [a]) => {
                if is_array_expr(&raw_args[0]) {
                    pg_expr(&format!(
                        "(SELECT CASE WHEN _v IS NULL THEN NULL ELSE ARRAY(SELECT _e FROM unnest(_v) WITH ORDINALITY AS _t(_e, _o) ORDER BY _o DESC) END FROM (SELECT ({a}) AS _v OFFSET 0) AS _rv)"
                    ))?
                } else if is_jsonb_expr(&raw_args[0]) {
                    pg_expr(&format!(
                        "(SELECT CASE WHEN _v IS NULL THEN NULL ELSE COALESCE((SELECT jsonb_agg(_e ORDER BY _o DESC) FROM jsonb_array_elements(to_jsonb(_v)) WITH ORDINALITY AS _t(_e, _o)), '[]'::JSONB) END FROM (SELECT ({a}) AS _v OFFSET 0) AS _rv)"
                    ))?
                } else {
                    fn_call("REVERSE", vec![a.clone()], false, None)
                }
            }
            ("replace", [a, b, c]) => {
                fn_call("REPLACE", vec![a.clone(), b.clone(), c.clone()], false, None)
            }
            ("split", [a, b]) => {
                fn_call("STRING_TO_ARRAY", vec![a.clone(), b.clone()], false, None)
            }
            ("regex_match" | "regexp_full_match", [a, b]) => {
                pg_expr(&format!("({a}) ~ ('^(?:' || ({b}) || ')$')"))?
            }
            ("left", [a, b]) => fn_call("LEFT", vec![a.clone(), cast_int(b.clone())], false, None),
            ("right", [a, b]) => {
                fn_call("RIGHT", vec![a.clone(), cast_int(b.clone())], false, None)
            }
            ("substring", [a, b]) => {
                let start = Expr::BinaryOp {
                    left: Box::new(b.clone()),
                    op: BinaryOperator::Plus,
                    right: Box::new(num_expr(1)),
                };
                fn_call("SUBSTR", vec![a.clone(), cast_int(start)], false, None)
            }
            ("substring", [a, b, c]) => {
                let start = Expr::BinaryOp {
                    left: Box::new(b.clone()),
                    op: BinaryOperator::Plus,
                    right: Box::new(num_expr(1)),
                };
                fn_call(
                    "SUBSTR",
                    vec![a.clone(), cast_int(start), cast_int(c.clone())],
                    false,
                    None,
                )
            }
            ("ceil", [a]) => fn_call("CEIL", vec![cast_f64(a.clone())], false, None),
            ("floor", [a]) => fn_call("FLOOR", vec![cast_f64(a.clone())], false, None),
            ("round", [a]) => {
                cast_f64(fn_call("ROUND", vec![cast_num(a.clone())], false, None))
            }
            ("round", [a, b]) => cast_f64(fn_call(
                "ROUND",
                vec![cast_num(a.clone()), cast_int(b.clone())],
                false,
                None,
            )),
            ("sign", [a]) => cast_bigint(fn_call("SIGN", vec![a.clone()], false, None)),
            ("sqrt", [a]) => fn_call("SQRT", vec![cast_f64(a.clone())], false, None),
            ("exp", [a]) => fn_call("EXP", vec![cast_f64(a.clone())], false, None),
            ("log", [a]) => fn_call("LN", vec![cast_f64(a.clone())], false, None),
            ("log10", [a]) => fn_call("LOG", vec![cast_f64(a.clone())], false, None),
            ("sin", [a]) => fn_call("SIN", vec![cast_f64(a.clone())], false, None),
            ("cos", [a]) => fn_call("COS", vec![cast_f64(a.clone())], false, None),
            ("tan", [a]) => fn_call("TAN", vec![cast_f64(a.clone())], false, None),
            ("cot", [a]) => fn_call("COT", vec![cast_f64(a.clone())], false, None),
            ("asin", [a]) => fn_call("ASIN", vec![cast_f64(a.clone())], false, None),
            ("acos", [a]) => fn_call("ACOS", vec![cast_f64(a.clone())], false, None),
            ("atan", [a]) => fn_call("ATAN", vec![cast_f64(a.clone())], false, None),
            ("degrees", [a]) => fn_call("DEGREES", vec![cast_f64(a.clone())], false, None),
            ("radians", [a]) => fn_call("RADIANS", vec![cast_f64(a.clone())], false, None),
            ("haversin", [a]) => {
                pg_expr(&format!("((1.0::double precision - COS(({a})::double precision)) / 2.0::double precision)"))?
            }
            ("isnan", [a]) => pg_expr(&format!("(({a})::double precision = 'NaN'::double precision)"))?,
            ("negate", [a]) => Expr::UnaryOp {
                op: UnaryOperator::Minus,
                expr: Box::new(Expr::Nested(Box::new(a.clone()))),
            },
            ("atan2", [a, b]) => {
                fn_call("ATAN2", vec![cast_f64(a.clone()), cast_f64(b.clone())], false, None)
            }
            ("pow" | "power", [a, b]) => {
                fn_call("POWER", vec![cast_f64(a.clone()), cast_f64(b.clone())], false, None)
            }
            ("cypher_convert.tostring", [a]) => cast_text(a.clone()),
            ("cypher_convert.tointeger", [a]) => pg_expr(&format!(
                "(SELECT CASE WHEN v IS NULL THEN NULL \
                 WHEN pg_typeof(v)::TEXT IN ('double precision', 'real', 'numeric') THEN TRUNC(v::TEXT::NUMERIC)::BIGINT \
                 WHEN BTRIM(v::TEXT) ~ '^[+-]?[0-9]+$' THEN \
                   CASE WHEN BTRIM(v::TEXT)::NUMERIC BETWEEN -9223372036854775808 AND 9223372036854775807 \
                   THEN BTRIM(v::TEXT)::BIGINT ELSE NULL END \
                 ELSE NULL END FROM (SELECT ({a}) AS v OFFSET 0) AS _conv)"
            ))?,
            ("cypher_convert.tofloat", [a]) => pg_expr(&format!(
                "(SELECT CASE WHEN v IS NULL THEN NULL \
                 WHEN BTRIM(v::TEXT) ~ '^[+-]?([0-9]+([.][0-9]*)?|[.][0-9]+)([eE][+-]?[0-9]+)?$' THEN BTRIM(v::TEXT)::DOUBLE PRECISION \
                 ELSE NULL END FROM (SELECT ({a}) AS v OFFSET 0) AS _conv)"
            ))?,
            ("cypher_convert.toboolean", [a]) => pg_expr(&format!(
                "(SELECT CASE WHEN v IS NULL THEN NULL \
                 WHEN LOWER(BTRIM(v::TEXT)) IN ('true', 'false') THEN LOWER(BTRIM(v::TEXT))::BOOLEAN \
                 ELSE NULL END FROM (SELECT ({a}) AS v OFFSET 0) AS _conv)"
            ))?,
            ("cypher_range", [a, b]) => pg_expr(&format!(
                "ARRAY(SELECT v FROM generate_series(({a})::bigint, ({b})::bigint) AS _g(v))"
            ))?,
            ("cypher_range", [a, b, c]) => pg_expr(&format!(
                "ARRAY(SELECT v FROM generate_series(({a})::bigint, ({b})::bigint, ({c})::bigint) AS _g(v))"
            ))?,
            ("head", [a]) => pg_expr(&format!("({a})[1]"))?,
            ("last", [a]) => pg_expr(&format!("({a})[CARDINALITY({a})]"))?,
            ("tail", [a]) => pg_expr(&format!("({a})[2:CARDINALITY({a})]"))?,
            ("isempty", [a]) => {
                let arg = match a {
                    Expr::Value(ValueWithSpan {
                        value: Value::SingleQuotedString(_),
                        ..
                    }) => cast_text(a.clone()),
                    _ => a.clone(),
                };
                pg_expr(&format!("(to_jsonb({arg}) IN ('[]'::jsonb, '\"\"'::jsonb))"))?
            }
            ("cypher_coalesce", _) => fn_call("COALESCE", args, false, None),
            ("cypher_xor", [a, b]) => pg_expr(&format!("(({a}) <> ({b}))"))?,
            ("map", _) => {
                if args.is_empty() {
                    pg_expr("'{}'::JSONB")?
                } else {
                    let mut parts = Vec::with_capacity(args.len());
                    for pair in args.chunks(2) {
                        parts.push(format!("({})::TEXT", pair[0]));
                        parts.push(to_jsonb_sql(&pair[1]));
                    }
                    pg_expr(&format!("jsonb_build_object({})", parts.join(", ")))?
                }
            }
            ("property", [obj_e, key_e]) => render_property_fn(obj_e, key_e, &raw_args[0], &raw_args[1])?,
            ("cypher_subscript", [xs_e, idx_e]) => render_subscript_fn(xs_e, idx_e, &raw_args[0])?,
            ("cypher_slice", [xs_e, s_e, e_e]) => render_slice_fn(xs_e, s_e, e_e, &raw_args[0])?,
            ("cypher_in", _) => return Err("IN requires a compatible, native scalar array".into()),
            (n, _) if n.starts_with("cypher_temporal.") => {
                render_temporal_fn(n, &args, raw_args, lvl, mapping)?
            }
            _ => {
                // User-defined or PostgreSQL catalog function declared in mapping.functions
                let decl = mapping
                    .get("functions")
                    .and_then(Json::as_array)
                    .and_then(|fns| {
                        fns.iter().find(|d| {
                            d.get("name")
                                .and_then(Json::as_str)
                                .is_some_and(|n| n.eq_ignore_ascii_case(name))
                                && d.get("argTypes")
                                    .and_then(Json::as_array)
                                    .is_some_and(|a| a.len() == args.len())
                        })
                    })
                    .ok_or_else(|| format!("unsupported SQL function {name}"))?;
                let sql_name = decl["sqlName"].as_str().ok_or("function.sqlName")?;
                let parts: Vec<ObjectNamePart> = sql_name
                    .split('.')
                    .map(|p| ObjectNamePart::Identifier(qident(p)))
                    .collect();
                Expr::Function(Function {
                    name: ObjectName(parts),
                    uses_odbc_syntax: false,
                    parameters: FunctionArguments::None,
                    args: FunctionArguments::List(FunctionArgumentList {
                        duplicate_treatment: None,
                        args: args
                            .into_iter()
                            .map(|e| FunctionArg::Unnamed(FunctionArgExpr::Expr(e)))
                            .collect(),
                        clauses: vec![],
                    }),
                    filter: None,
                    null_treatment: None,
                    over: None,
                    within_group: vec![],
                })
            }
        });
    }
    if let Some(a) = obj.get("agg") {
        let arg = render_expr(&a["arg"], lvl, mapping)?;
        return Ok(match a["fn"].as_str().ok_or("agg.fn")? {
            "countStar" => render_expr(&Json::String("countStar".into()), lvl, mapping)?,
            "count" => fn_call("COUNT", vec![arg], false, None),
            "countDistinct" => fn_call("COUNT", vec![arg], true, None),
            "sum" => fn_call(
                "COALESCE",
                vec![fn_call("SUM", vec![arg], false, None), num_expr(0)],
                false,
                None,
            ),
            "avg" => fn_call("AVG", vec![arg], false, None),
            "min" => fn_call("MIN", vec![arg], false, None),
            "max" => fn_call("MAX", vec![arg], false, None),
            "collectList" => {
                // PostgreSQL cannot choose an ARRAY_AGG overload for an untyped literal.
                let arg = match &arg {
                    Expr::Value(ValueWithSpan { value: Value::Null | Value::SingleQuotedString(_), .. }) =>
                        pg_expr(&format!("({arg})::TEXT"))?,
                    _ => arg,
                };
                let ordinal = qident(&alias_name(lvl, 0));
                return pg_expr(&format!(
                    "COALESCE(ARRAY_AGG({arg} ORDER BY {ordinal}.ordinality), '{{}}')"
                ));
            }
            "collect" => {
                let agg = fn_call(
                    "ARRAY_AGG",
                    vec![arg.clone()],
                    false,
                    Some(Expr::IsNotNull(Box::new(arg))),
                );
                fn_call("COALESCE", vec![agg, str_expr("{}")], false, None)
            }
            "collectDistinct" => {
                let agg = fn_call(
                    "ARRAY_AGG",
                    vec![arg.clone()],
                    true,
                    Some(Expr::IsNotNull(Box::new(arg))),
                );
                fn_call("COALESCE", vec![agg, str_expr("{}")], false, None)
            }
            other => return Err(format!("unknown agg fn: {other}")),
        });
    }
    if let Some(q) = obj.get("exists") {
        return Ok(Expr::Exists {
            subquery: Box::new(render_query(q, lvl + 1, mapping)?),
            negated: false,
        });
    }
    if let Some(q) = obj.get("sub") {
        return Ok(Expr::Subquery(Box::new(render_query(q, lvl + 1, mapping)?)));
    }
    Err(format!("unsupported SQL expr: {v}"))
}

fn pg_expr(sql: &str) -> Result<Expr, String> {
    use datafusion::sql::sqlparser::{dialect::PostgreSqlDialect, parser::Parser};
    Parser::new(&PostgreSqlDialect {})
        .try_with_sql(sql)
        .map_err(|e| e.to_string())?
        .parse_expr()
        .map_err(|e| e.to_string())
}

fn to_jsonb_sql(e: &Expr) -> String {
    match e {
        Expr::Value(ValueWithSpan {
            value: Value::SingleQuotedString(_) | Value::Null,
            ..
        }) => format!("to_jsonb(({e})::TEXT)"),
        _ => format!("to_jsonb({e})"),
    }
}

fn is_float_expr(v: &Json) -> bool {
    let Some(obj) = v.as_object() else {
        return false;
    };
    if let Some(lit) = obj.get("lit") {
        return lit.get("float").is_some();
    }
    if let Some(f) = obj.get("fn")
        && let Some(name) = f.get("name").and_then(Json::as_str)
    {
        return matches!(
            name.to_ascii_lowercase().as_str(),
            "pow" | "power" | "sqrt" | "exp" | "log" | "log10" | "sin" | "cos" | "tan"
                | "cot" | "asin" | "acos" | "atan" | "atan2" | "ceil" | "floor" | "round"
                | "pi" | "e" | "rand" | "degrees" | "radians" | "haversin"
                | "cypher_convert.tofloat"
        );
    }
    if let Some(a) = obj.get("arith") {
        return is_float_expr(&a["a"]) || is_float_expr(&a["b"]);
    }
    false
}

fn is_text_expr(v: &Json) -> bool {
    let Some(obj) = v.as_object() else {
        return false;
    };
    if let Some(lit) = obj.get("lit") {
        return lit.get("string").is_some();
    }
    if let Some(f) = obj.get("fn")
        && let Some(name) = f.get("name").and_then(Json::as_str)
    {
        return matches!(
            name.to_ascii_lowercase().as_str(),
            "tolower" | "toupper" | "trim" | "ltrim" | "rtrim" | "left" | "right" | "substring" | "replace" | "cypher_convert.tostring"
        );
    }
    false
}

fn lit_kind(v: &Json) -> Option<&'static str> {
    let obj = v.as_object()?;
    if let Some(lit) = obj.get("lit") {
        if lit.as_str() == Some("null") {
            return None;
        }
        if lit.get("int").is_some() {
            return Some("int");
        }
        if lit.get("float").is_some() {
            return Some("float");
        }
        if lit.get("string").is_some() {
            return Some("string");
        }
        if lit.get("bool").is_some() {
            return Some("bool");
        }
    }
    if obj.contains_key("array") {
        return Some("array");
    }
    if let Some(f) = obj.get("fn")
        && let Some(name) = f.get("name").and_then(Json::as_str)
    {
        if name.eq_ignore_ascii_case("map") {
            return Some("map");
        }
        if name.to_ascii_lowercase().starts_with("cypher_temporal.") {
            return Some("temporal");
        }
    }
    None
}

fn array_needs_jsonb(xs: &[Json]) -> bool {
    let mut kind: Option<&'static str> = None;
    for e in xs {
        if e.get("array").is_some() || is_jsonb_expr(e) {
            return true;
        }
        if let Some(k) = lit_kind(e) {
            match kind {
                None => kind = Some(k),
                Some(prev) if prev == k => {}
                Some(_) => return true,
            }
        }
    }
    false
}

fn is_jsonb_expr(v: &Json) -> bool {
    let Some(obj) = v.as_object() else {
        return false;
    };
    if let Some(xs) = obj.get("array").and_then(Json::as_array) {
        return array_needs_jsonb(xs);
    }
    if let Some(a) = obj.get("arith") {
        return is_jsonb_expr(&a["a"])
            || is_jsonb_expr(&a["b"])
            || (a["op"].as_str() == Some("add") && is_array_expr(&a["a"]) != is_array_expr(&a["b"]));
    }
    if let Some(f) = obj.get("fn")
        && let Some(name) = f.get("name").and_then(Json::as_str)
    {
        let lo = name.to_ascii_lowercase();
        if matches!(lo.as_str(), "map" | "property") {
            return true;
        }
        if matches!(lo.as_str(), "cypher_subscript" | "cypher_slice" | "head" | "last" | "tail" | "reverse")
            && let Some(args) = f.get("args").and_then(Json::as_array)
            && let Some(first) = args.first()
        {
            return is_jsonb_expr(first);
        }
    }
    false
}

fn is_array_expr(v: &Json) -> bool {
    let Some(obj) = v.as_object() else {
        return false;
    };
    if let Some(xs) = obj.get("array").and_then(Json::as_array) {
        return !array_needs_jsonb(xs);
    }
    if let Some(f) = obj.get("fn")
        && let Some(name) = f.get("name").and_then(Json::as_str)
    {
        return matches!(
            name.to_ascii_lowercase().as_str(),
            "cypher_range" | "tail" | "split"
        );
    }
    if let Some(a) = obj.get("agg") {
        return matches!(
            a.get("fn").and_then(Json::as_str),
            Some("collect") | Some("collectDistinct") | Some("collectList")
        );
    }
    false
}

fn render_subscript_fn(xs_e: &Expr, idx_e: &Expr, raw_xs: &Json) -> Result<Expr, String> {
    if is_array_expr(raw_xs) {
        pg_expr(&format!(
            "(SELECT CASE \
             WHEN _a IS NULL OR _i IS NULL THEN NULL \
             WHEN _i < 0 THEN _a[CARDINALITY(_a) + _i + 1] \
             ELSE _a[_i + 1] END \
             FROM (SELECT ({xs_e}) AS _a, ({idx_e})::BIGINT AS _i OFFSET 0) AS _sub)"
        ))
    } else {
        pg_expr(&format!(
            "(SELECT CASE \
             WHEN _a IS NULL OR _i IS NULL THEN NULL \
             WHEN jsonb_typeof(to_jsonb(_a)) = 'object' THEN \
               CASE WHEN jsonb_typeof(to_jsonb(_a) -> (_i::TEXT)) = 'null' THEN NULL ELSE to_jsonb(_a) -> (_i::TEXT) END \
             WHEN jsonb_typeof(to_jsonb(_a)) = 'array' THEN \
               CASE WHEN jsonb_typeof(to_jsonb(_a) -> ((_i::TEXT)::INT)) = 'null' THEN NULL ELSE to_jsonb(_a) -> ((_i::TEXT)::INT) END \
             ELSE NULL END \
             FROM (SELECT ({xs_e}) AS _a, ({idx_e}) AS _i OFFSET 0) AS _sub)"
        ))
    }
}

fn render_slice_fn(xs_e: &Expr, s_e: &Expr, e_e: &Expr, raw_xs: &Json) -> Result<Expr, String> {
    if is_array_expr(raw_xs) {
        pg_expr(&format!(
            "(SELECT CASE \
             WHEN _a IS NULL OR _s IS NULL OR _e IS NULL THEN NULL \
             ELSE _a[ \
               GREATEST(1, CASE WHEN _s < 0 THEN CARDINALITY(_a) + _s + 1 ELSE _s + 1 END) : \
               LEAST(CARDINALITY(_a), CASE WHEN _e < 0 THEN CARDINALITY(_a) + _e ELSE _e END) \
             ] END \
             FROM (SELECT ({xs_e}) AS _a, ({s_e})::BIGINT AS _s, ({e_e})::BIGINT AS _e OFFSET 0) AS _sl)"
        ))
    } else {
        pg_expr(&format!(
            "(SELECT CASE \
             WHEN _a IS NULL OR _s IS NULL OR _e IS NULL THEN NULL \
             ELSE COALESCE((SELECT jsonb_agg(_v ORDER BY _o) \
               FROM jsonb_array_elements(to_jsonb(_a)) WITH ORDINALITY AS _t(_v, _o) \
               WHERE _o >= GREATEST(1, CASE WHEN _s < 0 THEN jsonb_array_length(to_jsonb(_a)) + _s + 1 ELSE _s + 1 END) \
                 AND _o <= LEAST(jsonb_array_length(to_jsonb(_a)), CASE WHEN _e < 0 THEN jsonb_array_length(to_jsonb(_a)) + _e ELSE _e END)), '[]'::JSONB) \
             END \
             FROM (SELECT ({xs_e}) AS _a, ({s_e})::BIGINT AS _s, ({e_e})::BIGINT AS _e OFFSET 0) AS _sl)"
        ))
    }
}

fn render_property_fn(obj_e: &Expr, key_e: &Expr, _raw_obj: &Json, raw_key: &Json) -> Result<Expr, String> {
    let key_lit = raw_key
        .get("lit")
        .and_then(|l| l.get("string"))
        .and_then(|s| s.get("value"))
        .and_then(Json::as_str);
    if let Some(k) = key_lit {
        let temporal_sql = match k {
            "year" => Some("EXTRACT(YEAR FROM _o)::BIGINT"),
            "quarter" => Some("EXTRACT(QUARTER FROM _o)::BIGINT"),
            "month" => Some("EXTRACT(MONTH FROM _o)::BIGINT"),
            "week" => Some("EXTRACT(WEEK FROM _o)::BIGINT"),
            "weekYear" => Some("EXTRACT(ISOYEAR FROM _o)::BIGINT"),
            "day" => Some("EXTRACT(DAY FROM _o)::BIGINT"),
            "ordinalDay" => Some("EXTRACT(DOY FROM _o)::BIGINT"),
            "dayOfWeek" | "weekDay" => Some("EXTRACT(ISODOW FROM _o)::BIGINT"),
            "dayOfQuarter" => Some("(_o::DATE - DATE_TRUNC('quarter', _o::DATE)::DATE + 1)::BIGINT"),
            "hour" => Some("EXTRACT(HOUR FROM _o)::BIGINT"),
            "minute" => Some("EXTRACT(MINUTE FROM _o)::BIGINT"),
            "second" => Some("FLOOR(EXTRACT(SECOND FROM _o))::BIGINT"),
            "millisecond" => Some("(FLOOR(EXTRACT(MILLISECONDS FROM _o))::BIGINT % 1000)"),
            "microsecond" => Some("(FLOOR(EXTRACT(MICROSECONDS FROM _o))::BIGINT % 1000000)"),
            "nanosecond" => Some("((FLOOR(EXTRACT(MICROSECONDS FROM _o))::BIGINT % 1000000) * 1000)"),
            "epochSeconds" => Some("FLOOR(EXTRACT(EPOCH FROM _o))::BIGINT"),
            "epochMillis" => Some("FLOOR(EXTRACT(EPOCH FROM _o) * 1000)::BIGINT"),
            "years" => Some("EXTRACT(YEAR FROM _o)::BIGINT"),
            "quarters" => Some("(EXTRACT(YEAR FROM _o)::BIGINT * 4 + EXTRACT(MONTH FROM _o)::BIGINT / 3)"),
            "months" => Some("(EXTRACT(YEAR FROM _o)::BIGINT * 12 + EXTRACT(MONTH FROM _o)::BIGINT)"),
            "weeks" => Some("(EXTRACT(DAY FROM _o)::BIGINT / 7)"),
            "days" => Some("EXTRACT(DAY FROM _o)::BIGINT"),
            "hours" => Some("TRUNC(EXTRACT(EPOCH FROM _o) / 3600)::BIGINT"),
            "minutes" => Some("TRUNC(EXTRACT(EPOCH FROM _o) / 60)::BIGINT"),
            "seconds" => Some("TRUNC(EXTRACT(EPOCH FROM _o))::BIGINT"),
            "milliseconds" => Some("TRUNC(EXTRACT(EPOCH FROM _o) * 1000)::BIGINT"),
            "microseconds" => Some("TRUNC(EXTRACT(EPOCH FROM _o) * 1000000)::BIGINT"),
            "nanoseconds" => Some("TRUNC(EXTRACT(EPOCH FROM _o) * 1000000000)::BIGINT"),
            "monthsOfYear" => Some("(EXTRACT(MONTH FROM _o)::BIGINT % 12)"),
            "minutesOfHour" => Some("(EXTRACT(MINUTE FROM _o)::BIGINT % 60)"),
            "secondsOfMinute" => Some("(FLOOR(EXTRACT(SECOND FROM _o))::BIGINT % 60)"),
            "millisecondsOfSecond" => Some("(FLOOR(EXTRACT(MILLISECONDS FROM _o))::BIGINT % 1000)"),
            "microsecondsOfSecond" => Some("(FLOOR(EXTRACT(MICROSECONDS FROM _o))::BIGINT % 1000000)"),
            "nanosecondsOfSecond" => Some("((FLOOR(EXTRACT(MICROSECONDS FROM _o))::BIGINT % 1000000) * 1000)"),
            _ => None,
        };
        if let Some(tsql) = temporal_sql {
            // PostgreSQL checks every CASE arm against the input's static type.
            // Normalize the object arm and cast temporal inputs through text so
            // both arms also parse for typed columns and JSONB maps.
            let timestamp = tsql.replace("_o", "(_o::TEXT)::TIMESTAMP");
            let timestamptz = tsql.replace("_o", "(_o::TEXT)::TIMESTAMPTZ");
            let extra = if k == "dayOfQuarter" {
                String::new()
            } else {
                let time = tsql.replace("_o", "(_o::TEXT)::TIME");
                let timetz = tsql.replace("_o", "(_o::TEXT)::TIMETZ");
                let interval = tsql.replace("_o", "(_o::TEXT)::INTERVAL");
                format!(
                    "WHEN pg_typeof(_o) = 'time'::REGTYPE THEN to_jsonb({time}) \
                     WHEN pg_typeof(_o) = 'timetz'::REGTYPE THEN to_jsonb({timetz}) \
                     WHEN pg_typeof(_o) = 'interval'::REGTYPE THEN to_jsonb({interval})"
                )
            };
            return pg_expr(&format!(
                "(SELECT CASE \
                 WHEN _o IS NULL THEN NULL \
                 WHEN pg_typeof(_o) IN ('date'::REGTYPE, 'timestamp'::REGTYPE) THEN to_jsonb({timestamp}) \
                 WHEN pg_typeof(_o) = 'timestamptz'::REGTYPE THEN to_jsonb({timestamptz}) \
                 {extra} \
                 ELSE NULLIF(to_jsonb(_o) -> ({key_e})::TEXT, 'null'::JSONB) END \
                 FROM (SELECT ({obj_e}) AS _o OFFSET 0) AS _p)"
            ));
        }
    }
    pg_expr(&format!(
        "(SELECT CASE \
         WHEN _o IS NULL OR _k IS NULL THEN NULL \
         WHEN jsonb_typeof(to_jsonb(_o) -> (_k::TEXT)) = 'null' THEN NULL \
         ELSE to_jsonb(_o) -> (_k::TEXT) END \
         FROM (SELECT ({obj_e}) AS _o, ({key_e}) AS _k OFFSET 0) AS _p)"
    ))
}

fn extract_map_fields(raw: &Json, lvl: usize, mapping: &Json) -> Result<Option<std::collections::HashMap<String, Expr>>, String> {
    let Some(f) = raw.get("fn") else {
        return Ok(None);
    };
    if f.get("name").and_then(Json::as_str) != Some("map") {
        return Ok(None);
    }
    let Some(args) = f.get("args").and_then(Json::as_array) else {
        return Ok(None);
    };
    let mut map = std::collections::HashMap::new();
    for pair in args.chunks(2) {
        if pair.len() != 2 {
            return Ok(None);
        }
        let Some(k) = pair[0]
            .get("lit")
            .and_then(|l| l.get("string"))
            .and_then(|s| s.get("value"))
            .and_then(Json::as_str)
        else {
            return Ok(None);
        };
        map.insert(k.to_string(), render_expr(&pair[1], lvl, mapping)?);
    }
    Ok(Some(map))
}

fn date_from_map(fields: &std::collections::HashMap<String, Expr>) -> String {
    let base = fields
        .get("date")
        .or_else(|| fields.get("datetime"))
        .map(|e| format!("({e})::DATE"));
    let y = fields
        .get("year")
        .map(|e| format!("({e})::INT"))
        .unwrap_or_else(|| match &base {
            Some(b) if fields.contains_key("week") => format!("EXTRACT(ISOYEAR FROM {b})::INT"),
            Some(b) => format!("EXTRACT(YEAR FROM {b})::INT"),
            None => "1".into(),
        });
    if let Some(w) = fields.get("week") {
        let dow = fields
            .get("dayOfWeek")
            .map(|e| format!("({e})::INT"))
            .unwrap_or_else(|| match &base {
                Some(b) => format!("EXTRACT(ISODOW FROM {b})::INT"),
                None => "1".into(),
            });
        return format!(
            "(MAKE_DATE({y}, 1, 4) - (EXTRACT(ISODOW FROM MAKE_DATE({y}, 1, 4))::INT - 1) + (({w})::INT - 1) * 7 + ({dow} - 1))"
        );
    }
    if let Some(od) = fields.get("ordinalDay") {
        return format!("(MAKE_DATE({y}, 1, 1) + (({od})::INT - 1))");
    }
    if let Some(q) = fields.get("quarter") {
        let doq = fields
            .get("dayOfQuarter")
            .map(|e| format!("({e})::INT"))
            .unwrap_or_else(|| match &base {
                Some(b) => format!("({b} - DATE_TRUNC('quarter', {b})::DATE + 1)::INT"),
                None => "1".into(),
            });
        return format!("(MAKE_DATE({y}, (({q})::INT - 1) * 3 + 1, 1) + ({doq} - 1))");
    }
    let m = fields
        .get("month")
        .map(|e| format!("({e})::INT"))
        .unwrap_or_else(|| match &base {
            Some(b) => format!("EXTRACT(MONTH FROM {b})::INT"),
            None => "1".into(),
        });
    let d = fields
        .get("day")
        .map(|e| format!("({e})::INT"))
        .unwrap_or_else(|| match &base {
            Some(b) => format!("EXTRACT(DAY FROM {b})::INT"),
            None => "1".into(),
        });
    format!("MAKE_DATE({y}, {m}, {d})")
}

fn time_secs_from_map(fields: &std::collections::HashMap<String, Expr>) -> String {
    let s = fields.get("second").map(|e| format!("({e})::DOUBLE PRECISION")).unwrap_or_else(|| "0.0".into());
    let ms = fields.get("millisecond").map(|e| format!(" + ({e})::DOUBLE PRECISION / 1000.0")).unwrap_or_default();
    let us = fields.get("microsecond").map(|e| format!(" + ({e})::DOUBLE PRECISION / 1000000.0")).unwrap_or_default();
    let ns = fields.get("nanosecond").map(|e| format!(" + ({e})::DOUBLE PRECISION / 1000000000.0")).unwrap_or_default();
    format!("({s}{ms}{us}{ns})")
}

fn time_from_map(fields: &std::collections::HashMap<String, Expr>) -> String {
    let base = fields
        .get("time")
        .or_else(|| fields.get("datetime"))
        .map(|e| format!("({e})::TIME"));
    let h = fields
        .get("hour")
        .map(|e| format!("({e})::INT"))
        .unwrap_or_else(|| match &base {
            Some(b) => format!("EXTRACT(HOUR FROM {b})::INT"),
            None => "0".into(),
        });
    let mi = fields
        .get("minute")
        .map(|e| format!("({e})::INT"))
        .unwrap_or_else(|| match &base {
            Some(b) => format!("EXTRACT(MINUTE FROM {b})::INT"),
            None => "0".into(),
        });
    let has_sec = fields.contains_key("second")
        || fields.contains_key("millisecond")
        || fields.contains_key("microsecond")
        || fields.contains_key("nanosecond");
    let sec = if has_sec {
        time_secs_from_map(fields)
    } else if let Some(b) = &base {
        format!("EXTRACT(SECOND FROM {b})::DOUBLE PRECISION")
    } else {
        "0.0".into()
    };
    format!("MAKE_TIME({h}, {mi}, {sec})")
}

fn render_temporal_fn(
    name: &str,
    args: &[Expr],
    raw_args: &[Json],
    lvl: usize,
    mapping: &Json,
) -> Result<Expr, String> {
    let is_null_lit = |i: usize| raw_args.get(i).and_then(|v| v.get("lit")).and_then(Json::as_str) == Some("null");
    match name {
        "cypher_temporal.date" => match args {
            [] => pg_expr("CURRENT_DATE"),
            [a] => {
                if is_null_lit(0) {
                    return pg_expr("NULL::DATE");
                }
                if let Some(fields) = extract_map_fields(&raw_args[0], lvl, mapping)? {
                    return pg_expr(&date_from_map(&fields));
                }
                pg_expr(&format!(
                    "(SELECT CASE WHEN _v IS NULL THEN NULL \
                     WHEN pg_typeof(_v)::TEXT IN ('date', 'timestamp without time zone', 'timestamp with time zone') THEN _v::DATE \
                     WHEN _v::TEXT ~ '^[0-9]{{4}}$' THEN (_v::TEXT || '-01-01')::DATE \
                     WHEN _v::TEXT ~ '^[0-9]{{4}}-[0-9]{{2}}$' THEN (_v::TEXT || '-01')::DATE \
                     ELSE _v::TEXT::DATE END FROM (SELECT ({a}) AS _v OFFSET 0) AS _t)"
                ))
            }
            _ => Err(format!("unsupported arity for {name}")),
        },
        "cypher_temporal.localdatetime" => match args {
            [] => pg_expr("LOCALTIMESTAMP"),
            [a] => {
                if is_null_lit(0) {
                    return pg_expr("NULL::TIMESTAMP");
                }
                if let Some(fields) = extract_map_fields(&raw_args[0], lvl, mapping)? {
                    let d = date_from_map(&fields);
                    let t = time_from_map(&fields);
                    return pg_expr(&format!("(({d}) + {t})"));
                }
                pg_expr(&format!(
                    "(SELECT CASE WHEN _v IS NULL THEN NULL \
                     WHEN pg_typeof(_v)::TEXT IN ('timestamp without time zone', 'timestamp with time zone', 'date') THEN _v::TIMESTAMP \
                     ELSE _v::TEXT::TIMESTAMP END FROM (SELECT ({a}) AS _v OFFSET 0) AS _t)"
                ))
            }
            _ => Err(format!("unsupported arity for {name}")),
        },
        "cypher_temporal.datetime" => match args {
            [] => pg_expr("CURRENT_TIMESTAMP"),
            [a] => {
                if is_null_lit(0) {
                    return pg_expr("NULL::TIMESTAMPTZ");
                }
                if let Some(fields) = extract_map_fields(&raw_args[0], lvl, mapping)? {
                    if let Some(es) = fields.get("epochSeconds") {
                        let ns = fields.get("nanosecond").map(|e| format!(" + ({e})::DOUBLE PRECISION / 1000000000.0")).unwrap_or_default();
                        return pg_expr(&format!("to_timestamp(({es})::DOUBLE PRECISION{ns})"));
                    }
                    if let Some(em) = fields.get("epochMillis") {
                        return pg_expr(&format!("to_timestamp(({em})::DOUBLE PRECISION / 1000.0)"));
                    }
                    let d = date_from_map(&fields);
                    let t = time_from_map(&fields);
                    let tz = fields.get("timezone").map(|e| format!("({e})::TEXT")).unwrap_or_else(|| "'UTC'".into());
                    return pg_expr(&format!("((({d}) + {t}) AT TIME ZONE {tz})"));
                }
                pg_expr(&format!(
                    "(SELECT CASE WHEN _v IS NULL THEN NULL \
                     WHEN pg_typeof(_v)::TEXT IN ('timestamp with time zone', 'timestamp without time zone', 'date') THEN _v::TIMESTAMPTZ \
                     ELSE _v::TEXT::TIMESTAMPTZ END FROM (SELECT ({a}) AS _v OFFSET 0) AS _t)"
                ))
            }
            _ => Err(format!("unsupported arity for {name}")),
        },
        "cypher_temporal.localtime" => match args {
            [] => pg_expr("LOCALTIME"),
            [a] => {
                if is_null_lit(0) {
                    return pg_expr("NULL::TIME");
                }
                if let Some(fields) = extract_map_fields(&raw_args[0], lvl, mapping)? {
                    return pg_expr(&time_from_map(&fields));
                }
                pg_expr(&format!(
                    "(SELECT CASE WHEN _v IS NULL THEN NULL \
                     WHEN pg_typeof(_v)::TEXT IN ('time without time zone', 'time with time zone', 'timestamp without time zone', 'timestamp with time zone') THEN _v::TIME \
                     ELSE _v::TEXT::TIME END FROM (SELECT ({a}) AS _v OFFSET 0) AS _t)"
                ))
            }
            _ => Err(format!("unsupported arity for {name}")),
        },
        "cypher_temporal.time" => match args {
            [] => pg_expr("CURRENT_TIME"),
            [a] => {
                if is_null_lit(0) {
                    return pg_expr("NULL::TIMETZ");
                }
                if let Some(fields) = extract_map_fields(&raw_args[0], lvl, mapping)? {
                    let t = time_from_map(&fields);
                    let tz = fields.get("timezone").map(|e| format!("({e})::TEXT")).unwrap_or_else(|| "'+00:00'".into());
                    return pg_expr(&format!("(({t})::TEXT || {tz})::TIMETZ"));
                }
                pg_expr(&format!(
                    "(SELECT CASE WHEN _v IS NULL THEN NULL \
                     WHEN pg_typeof(_v)::TEXT IN ('time with time zone', 'timestamp with time zone') THEN _v::TIMETZ \
                     WHEN pg_typeof(_v)::TEXT IN ('time without time zone', 'timestamp without time zone') THEN (_v::TIME::TEXT || '+00:00')::TIMETZ \
                     ELSE _v::TEXT::TIMETZ END FROM (SELECT ({a}) AS _v OFFSET 0) AS _t)"
                ))
            }
            _ => Err(format!("unsupported arity for {name}")),
        },
        "cypher_temporal.duration" => match args {
            [a] => {
                if is_null_lit(0) {
                    return pg_expr("NULL::INTERVAL");
                }
                if let Some(fields) = extract_map_fields(&raw_args[0], lvl, mapping)? {
                    let yrs = fields.get("years").map(|e| format!("({e})::INT")).unwrap_or_else(|| "0".into());
                    let qtrs = fields.get("quarters").map(|e| format!(" + ({e})::INT * 3")).unwrap_or_default();
                    let mons = fields.get("months").map(|e| format!("({e})::INT")).unwrap_or_else(|| "0".into());
                    let wks = fields.get("weeks").map(|e| format!("({e})::INT")).unwrap_or_else(|| "0".into());
                    let days = fields.get("days").map(|e| format!("({e})::INT")).unwrap_or_else(|| "0".into());
                    let hrs = fields.get("hours").map(|e| format!("({e})::INT")).unwrap_or_else(|| "0".into());
                    let mins = fields.get("minutes").map(|e| format!("({e})::INT")).unwrap_or_else(|| "0".into());
                    let secs = time_secs_from_map(&fields);
                    return pg_expr(&format!(
                        "MAKE_INTERVAL(years => {yrs}, months => ({mons}{qtrs}), weeks => {wks}, days => {days}, hours => {hrs}, mins => {mins}, secs => {secs})"
                    ));
                }
                pg_expr(&format!(
                    "(SELECT CASE WHEN _v IS NULL THEN NULL \
                     WHEN pg_typeof(_v)::TEXT = 'interval' THEN _v::INTERVAL \
                     ELSE _v::TEXT::INTERVAL END FROM (SELECT ({a}) AS _v OFFSET 0) AS _t)"
                ))
            }
            _ => Err(format!("unsupported arity for {name}")),
        },
        "cypher_temporal.datetime.fromepoch" => match args {
            [s, ns] => pg_expr(&format!("to_timestamp(({s})::DOUBLE PRECISION + ({ns})::DOUBLE PRECISION / 1000000000.0)")),
            [s] => pg_expr(&format!("to_timestamp(({s})::DOUBLE PRECISION)")),
            _ => Err(format!("unsupported arity for {name}")),
        },
        "cypher_temporal.datetime.fromepochmillis" => match args {
            [ms] => pg_expr(&format!("to_timestamp(({ms})::DOUBLE PRECISION / 1000.0)")),
            _ => Err(format!("unsupported arity for {name}")),
        },
        "cypher_temporal.duration.between" => match args {
            [a, b] => pg_expr(&format!(
                "(SELECT CASE WHEN _a IS NULL OR _b IS NULL THEN NULL \
                 WHEN pg_typeof(_a)::TEXT IN ('time without time zone', 'time with time zone') \
                   OR pg_typeof(_b)::TEXT IN ('time without time zone', 'time with time zone') \
                   THEN (CASE WHEN pg_typeof(_b)::TEXT = 'date' THEN TIME '00:00:00' ELSE _b::TEXT::TIME END \
                       - CASE WHEN pg_typeof(_a)::TEXT = 'date' THEN TIME '00:00:00' ELSE _a::TEXT::TIME END) \
                 ELSE AGE(_b::TEXT::TIMESTAMP, _a::TEXT::TIMESTAMP) END \
                 FROM (SELECT ({a}) AS _a, ({b}) AS _b OFFSET 0) AS _db)"
            )),
            _ => Err(format!("unsupported arity for {name}")),
        },
        "cypher_temporal.duration.indays" => match args {
            [a, b] => pg_expr(&format!(
                "(SELECT CASE WHEN _a IS NULL OR _b IS NULL THEN NULL \
                 WHEN pg_typeof(_a)::TEXT IN ('time without time zone', 'time with time zone') \
                   OR pg_typeof(_b)::TEXT IN ('time without time zone', 'time with time zone') THEN INTERVAL '0' \
                 ELSE MAKE_INTERVAL(days => (_b::TEXT::DATE - _a::TEXT::DATE)) END \
                 FROM (SELECT ({a}) AS _a, ({b}) AS _b OFFSET 0) AS _dd)"
            )),
            _ => Err(format!("unsupported arity for {name}")),
        },
        "cypher_temporal.duration.inseconds" => match args {
            [a, b] => pg_expr(&format!(
                "(SELECT CASE WHEN _a IS NULL OR _b IS NULL THEN NULL \
                 WHEN pg_typeof(_a)::TEXT IN ('time without time zone', 'time with time zone') \
                   OR pg_typeof(_b)::TEXT IN ('time without time zone', 'time with time zone') \
                   THEN MAKE_INTERVAL(secs => EXTRACT(EPOCH FROM ( \
                     CASE WHEN pg_typeof(_b)::TEXT = 'date' THEN TIME '00:00:00' ELSE _b::TEXT::TIME END \
                     - CASE WHEN pg_typeof(_a)::TEXT = 'date' THEN TIME '00:00:00' ELSE _a::TEXT::TIME END))) \
                 ELSE MAKE_INTERVAL(secs => EXTRACT(EPOCH FROM (_b::TEXT::TIMESTAMPTZ - _a::TEXT::TIMESTAMPTZ))) END \
                 FROM (SELECT ({a}) AS _a, ({b}) AS _b OFFSET 0) AS _ds)"
            )),
            _ => Err(format!("unsupported arity for {name}")),
        },
        "cypher_temporal.duration.inmonths" => match args {
            [a, b] => pg_expr(&format!(
                "(SELECT CASE WHEN _a IS NULL OR _b IS NULL THEN NULL \
                 WHEN pg_typeof(_a)::TEXT IN ('time without time zone', 'time with time zone') \
                   OR pg_typeof(_b)::TEXT IN ('time without time zone', 'time with time zone') THEN INTERVAL '0' \
                 ELSE MAKE_INTERVAL(months => (EXTRACT(YEAR FROM AGE(_b::TEXT::DATE, _a::TEXT::DATE))::INT * 12 + EXTRACT(MONTH FROM AGE(_b::TEXT::DATE, _a::TEXT::DATE))::INT)) END \
                 FROM (SELECT ({a}) AS _a, ({b}) AS _b OFFSET 0) AS _dm)"
            )),
            _ => Err(format!("unsupported arity for {name}")),
        },
        n if n.ends_with(".truncate") => {
            let cast = if n.contains(".date.") {
                "DATE"
            } else if n.contains(".localdatetime.") {
                "TIMESTAMP"
            } else if n.contains(".datetime.") {
                "TIMESTAMPTZ"
            } else if n.contains(".localtime.") {
                "TIME"
            } else {
                "TIMETZ"
            };
            match args {
                [u, v] | [u, v, _] => pg_expr(&format!(
                    "(SELECT CASE WHEN _u IS NULL OR _v IS NULL THEN NULL \
                     WHEN LOWER(_u::TEXT) = 'millennium' THEN MAKE_DATE((EXTRACT(YEAR FROM _v::TIMESTAMP)::INT / 1000) * 1000, 1, 1)::{cast} \
                     WHEN LOWER(_u::TEXT) = 'century' THEN MAKE_DATE((EXTRACT(YEAR FROM _v::TIMESTAMP)::INT / 100) * 100, 1, 1)::{cast} \
                     WHEN LOWER(_u::TEXT) = 'decade' THEN MAKE_DATE((EXTRACT(YEAR FROM _v::TIMESTAMP)::INT / 10) * 10, 1, 1)::{cast} \
                     WHEN LOWER(_u::TEXT) = 'weekyear' THEN (MAKE_DATE(EXTRACT(ISOYEAR FROM _v::TIMESTAMP)::INT, 1, 4) - (EXTRACT(ISODOW FROM MAKE_DATE(EXTRACT(ISOYEAR FROM _v::TIMESTAMP)::INT, 1, 4))::INT - 1))::{cast} \
                     ELSE DATE_TRUNC(_u::TEXT, _v::TIMESTAMP)::{cast} END \
                     FROM (SELECT ({u}) AS _u, ({v}) AS _v OFFSET 0) AS _tr)"
                )),
                _ => Err(format!("unsupported arity for {name}")),
            }
        }
        n if n.ends_with(".transaction") || n.ends_with(".statement") || n.ends_with(".realtime") => {
            let base = if n.ends_with(".statement") {
                "STATEMENT_TIMESTAMP()"
            } else if n.ends_with(".realtime") {
                "CLOCK_TIMESTAMP()"
            } else {
                "CURRENT_TIMESTAMP"
            };
            let cast = if n.contains(".date.") {
                "DATE"
            } else if n.contains(".localdatetime.") {
                "TIMESTAMP"
            } else if n.contains(".datetime.") {
                "TIMESTAMPTZ"
            } else if n.contains(".localtime.") {
                "TIME"
            } else {
                "TIMETZ"
            };
            match args {
                [] => pg_expr(&format!("({base})::{cast}")),
                [a] => {
                    if is_null_lit(0) {
                        pg_expr(&format!("NULL::{cast}"))
                    } else {
                        pg_expr(&format!("(CASE WHEN ({a}) IS NULL THEN NULL ELSE ({base})::{cast} END)"))
                    }
                }
                _ => Err(format!("unsupported arity for {name}")),
            }
        }
        _ => Err(format!("unsupported temporal function {name}")),
    }
}

fn render_array_cmp(op: &str, lhs: &Expr, rhs: &Expr) -> Result<Expr, String> {
    match op {
        "eq" | "ne" => {
            let eq_sql = format!(
                "(SELECT CASE \
                 WHEN _a IS NULL OR _b IS NULL THEN NULL \
                 WHEN CARDINALITY(_a) <> CARDINALITY(_b) THEN FALSE \
                 WHEN EXISTS (SELECT 1 FROM generate_series(1, CARDINALITY(_a)) AS _g(i) WHERE _a[i] <> _b[i]) THEN FALSE \
                 WHEN EXISTS (SELECT 1 FROM generate_series(1, CARDINALITY(_a)) AS _g(i) WHERE _a[i] IS NULL OR _b[i] IS NULL) THEN NULL \
                 ELSE TRUE END \
                 FROM (SELECT ({lhs}) AS _a, ({rhs}) AS _b) AS _p)"
            );
            if op == "ne" {
                pg_expr(&format!("(NOT {eq_sql})"))
            } else {
                pg_expr(&eq_sql)
            }
        }
        "lt" | "le" | "gt" | "ge" => {
            let sym = match op {
                "lt" => "<",
                "le" => "<=",
                "gt" => ">",
                "ge" => ">=",
                _ => unreachable!(),
            };
            pg_expr(&format!(
                "(SELECT CASE \
                 WHEN _a IS NULL OR _b IS NULL THEN NULL \
                 WHEN _diff.i IS NOT NULL THEN \
                   CASE WHEN _a[_diff.i] IS NULL OR _b[_diff.i] IS NULL THEN NULL \
                        ELSE (_a[_diff.i] {sym} _b[_diff.i]) END \
                 ELSE (CARDINALITY(_a) {sym} CARDINALITY(_b)) END \
                 FROM (SELECT ({lhs}) AS _a, ({rhs}) AS _b) AS _p \
                 LEFT JOIN LATERAL ( \
                   SELECT i FROM generate_series(1, LEAST(CARDINALITY(_a), CARDINALITY(_b))) AS _g(i) \
                   WHERE _a[i] IS NULL OR _b[i] IS NULL OR _a[i] <> _b[i] \
                   ORDER BY i LIMIT 1 \
                 ) AS _diff ON TRUE)"
            ))
        }
        other => Err(format!("unknown cmp op: {other}")),
    }
}

fn find_eq_lit(expr: &Json, lvl: usize, pos: usize, col: &str) -> Option<Json> {
    let obj = expr.as_object()?;
    if let Some(and) = obj.get("and") {
        return find_eq_lit(&and["a"], lvl, pos, col)
            .or_else(|| find_eq_lit(&and["b"], lvl, pos, col));
    }
    if let Some(cmp) = obj.get("cmp")
        && cmp["op"].as_str() == Some("eq")
    {
        let match_col = |x: &Json| {
            x.get("col").is_some_and(|c| {
                c["lvl"].as_u64() == Some(lvl as u64)
                    && c["pos"].as_u64() == Some(pos as u64)
                    && c["column"].as_str() == Some(col)
            })
        };
        if match_col(&cmp["a"]) && cmp["b"].get("lit").is_some() {
            return cmp["b"].get("lit").cloned();
        }
        if match_col(&cmp["b"]) && cmp["a"].get("lit").is_some() {
            return cmp["a"].get("lit").cloned();
        }
    }
    None
}

fn render_dependent_table(dt: &Json, alias: &str) -> Result<TableFactor, String> {
    let qi = |s: &str| format!("\"{}\"", s.replace('"', "\"\""));
    let src = dt["sourceTable"].as_str().ok_or("dependentTable.sourceTable")?;
    let mut proj: Vec<String> = dt["passThrough"]
        .as_array()
        .ok_or("dependentTable.passThrough")?
        .iter()
        .map(|c| Ok(qi(c.as_str().ok_or("passThrough col")?)))
        .collect::<Result<_, String>>()?;
    for w in dt["windows"].as_array().ok_or("dependentTable.windows")? {
        let w_alias = w["alias"].as_str().ok_or("window.alias")?;
        let fn_sql = if let Some(s) = w["fn"].as_str() {
            match s {
                "rowNumber" => "ROW_NUMBER()".to_string(),
                "rank" => "RANK()".to_string(),
                "denseRank" => "DENSE_RANK()".to_string(),
                other => return Err(format!("unknown window fn: {other}")),
            }
        } else if let Some(obj) = w["fn"].as_object() {
            if let Some(x) = obj.get("lag") {
                format!(
                    "LAG({}, {})",
                    qi(x["column"].as_str().ok_or("lag.column")?),
                    x["offset"].as_u64().ok_or("lag.offset")?
                )
            } else if let Some(x) = obj.get("lead") {
                format!(
                    "LEAD({}, {})",
                    qi(x["column"].as_str().ok_or("lead.column")?),
                    x["offset"].as_u64().ok_or("lead.offset")?
                )
            } else if let Some(x) = obj.get("sum") {
                format!("SUM({})", qi(x["column"].as_str().ok_or("sum.column")?))
            } else if let Some(x) = obj.get("avg") {
                format!("AVG({})", qi(x["column"].as_str().ok_or("avg.column")?))
            } else if let Some(x) = obj.get("min") {
                format!("MIN({})", qi(x["column"].as_str().ok_or("min.column")?))
            } else if let Some(x) = obj.get("max") {
                format!("MAX({})", qi(x["column"].as_str().ok_or("max.column")?))
            } else if let Some(x) = obj.get("count") {
                match x["column"].as_str() {
                    Some(c) => format!("COUNT({})", qi(c)),
                    None => "COUNT(*)".to_string(),
                }
            } else {
                return Err(format!("unknown window fn: {}", w["fn"]));
            }
        } else {
            return Err(format!("invalid window fn: {}", w["fn"]));
        };
        let mut over_parts = Vec::new();
        let part_by: Vec<String> = w["partitionBy"]
            .as_array()
            .ok_or("window.partitionBy")?
            .iter()
            .map(|c| Ok(qi(c.as_str().ok_or("partitionBy col")?)))
            .collect::<Result<_, String>>()?;
        if !part_by.is_empty() {
            over_parts.push(format!("PARTITION BY {}", part_by.join(", ")));
        }
        let ord_by: Vec<String> = w["orderBy"]
            .as_array()
            .ok_or("window.orderBy")?
            .iter()
            .map(|p| {
                let pair = p.as_array().ok_or("orderBy pair")?;
                let col = pair[0].as_str().ok_or("orderBy col")?;
                let dir = match pair[1].as_str().ok_or("orderBy dir")? {
                    "asc" => "ASC",
                    "desc" => "DESC",
                    other => return Err(format!("unknown dir {other}")),
                };
                Ok(format!("{} {dir}", qi(col)))
            })
            .collect::<Result<_, String>>()?;
        if !ord_by.is_empty() {
            over_parts.push(format!("ORDER BY {}", ord_by.join(", ")));
        }
        proj.push(format!("{fn_sql} OVER ({}) AS {}", over_parts.join(" "), qi(w_alias)));
    }
    let sql = format!("SELECT {} FROM {}", proj.join(", "), qi(src));
    use datafusion::sql::sqlparser::{dialect::PostgreSqlDialect, parser::Parser};
    let mut stmts = Parser::parse_sql(&PostgreSqlDialect {}, &sql)
        .map_err(|e| format!("dependentTable SQL parse error: {e} in {sql}"))?;
    let Some(ast::Statement::Query(q)) = stmts.pop() else {
        return Err("dependentTable did not parse as Query".into());
    };
    let mut b = DerivedRelationBuilder::default();
    b.lateral(false).subquery(q).alias(Some(table_alias(alias, &[])));
    let mut rel = RelationBuilder::default();
    rel.derived(b);
    rel.build()
        .map_err(|e| e.to_string())?
        .ok_or_else(|| "empty dependentTable relation".to_string())
}

fn render_table_function(
    tf: &Json,
    lvl: usize,
    pos: usize,
    conds: &[Json],
    alias: &str,
) -> Result<TableFactor, String> {
    let sql_fn = tf["sqlFunction"].as_str().ok_or("tableFunction.sqlFunction")?;
    let mut fn_args = Vec::new();
    for arg in tf["arguments"].as_array().ok_or("tableFunction.arguments")? {
        let col = arg["column"].as_str().ok_or("tableFnArg.column")?;
        let bound = conds
            .iter()
            .find_map(|c| find_eq_lit(c, lvl, pos, col))
            .or_else(|| {
                let dv = &arg["defaultValue"];
                if dv.is_null() { None } else { Some(dv.clone()) }
            });
        let Some(lit) = bound else {
            if arg["optional"].as_bool().unwrap_or(false) {
                continue;
            }
            return Err(format!("missing required table function argument {col}"));
        };
        let expr = render_lit(&lit)?;
        if let Some(pname) = arg["paramName"].as_str() {
            fn_args.push(FunctionArg::Named {
                name: qident(pname),
                arg: FunctionArgExpr::Expr(expr),
                operator: ast::FunctionArgOperator::Assignment,
            });
        } else {
            fn_args.push(FunctionArg::Unnamed(FunctionArgExpr::Expr(expr)));
        }
    }
    let parts: Vec<ObjectNamePart> = sql_fn
        .split('.')
        .map(|p| ObjectNamePart::Identifier(qident(p)))
        .collect();
    let mut b = TableRelationBuilder::default();
    b.name(ObjectName(parts))
        .args(Some(fn_args))
        .alias(Some(table_alias(alias, &[])));
    b.build().map_err(|e| e.to_string())
}

/// Move a target-only predicate from the trail output to the mapped target table.
fn rewrite_target_seed_expr(
    expr: &mut Json,
    lvl: usize,
    pos: usize,
    target_cols: &[&str],
    reads_target: &mut bool,
) -> Option<()> {
    let (kind, body) = expr.as_object_mut()?.iter_mut().next()?;
    match kind.as_str() {
        "col" => {
            if body["lvl"].as_u64()? != lvl as u64 || body["pos"].as_u64()? != pos as u64 {
                return None;
            }
            let col = body["column"].as_str()?.strip_prefix("t.")?;
            if !target_cols.contains(&col) {
                return None;
            }
            body["column"] = Json::String(col.to_owned());
            *reads_target = true;
        }
        "lit" => {}
        "cmp" | "and" | "or" | "strPred" => {
            rewrite_target_seed_expr(body.get_mut("a")?, lvl, pos, target_cols, reads_target)?;
            rewrite_target_seed_expr(body.get_mut("b")?, lvl, pos, target_cols, reads_target)?;
        }
        "not" | "isNull" | "isNotNull" => {
            rewrite_target_seed_expr(body, lvl, pos, target_cols, reads_target)?;
        }
        _ => return None,
    }
    Some(())
}

fn target_seed_predicates(
    conds: &[Json],
    lvl: usize,
    pos: usize,
    target_cols: &[&str],
    mapping: &Json,
) -> Result<Vec<String>, String> {
    let mut predicates = Vec::new();
    let mut pending: Vec<_> = conds.iter().rev().collect();
    while let Some(cond) = pending.pop() {
        if let Some(and) = cond.get("and") {
            pending.push(&and["b"]);
            pending.push(&and["a"]);
            continue;
        }
        let mut predicate = cond.clone();
        let mut reads_target = false;
        if rewrite_target_seed_expr(&mut predicate, lvl, pos, target_cols, &mut reads_target)
            .is_some()
            && reads_target
        {
            predicates.push(render_expr(&predicate, lvl, mapping)?.to_string());
        }
    }
    Ok(predicates)
}

/// A full scan of the recursive node table makes every non-null source key eligible.
fn is_unbound_magic_source(seed: &Json, target_table: &str, target_key: &[&str]) -> bool {
    let (Some([from]), Some(items), Some(filters)) = (
        seed["from"].as_array().map(Vec::as_slice),
        seed["items"].as_array(),
        seed["filter"].as_array(),
    ) else {
        return false;
    };
    from["item"]["table"].as_str() == Some(target_table)
        && items.len() == target_key.len()
        && filters.len() == target_key.len()
        && items
            .iter()
            .zip(filters)
            .zip(target_key)
            .all(|((item, filter), key)| {
                let expr = &item["expr"];
                expr["col"]["pos"].as_u64() == Some(0)
                    && expr["col"]["column"].as_str() == Some(*key)
                    && filter.get("isNotNull") == Some(expr)
            })
}

fn render_item(
    v: &Json,
    lvl: usize,
    pos: usize,
    conds: &[Json],
    mapping: &Json,
) -> Result<TableFactor, String> {
    let obj = v.as_object().ok_or_else(|| format!("invalid FROM item: {v}"))?;
    let a = alias_name(lvl, pos);
    if let Some(name) = obj.get("table").and_then(Json::as_str) {
        if let Some(dt) = mapping
            .get("dependentTables")
            .and_then(Json::as_array)
            .and_then(|dts| dts.iter().find(|d| d["name"].as_str() == Some(name)))
        {
            return render_dependent_table(dt, &a);
        }
        if let Some(tf) = mapping
            .get("tableFunctions")
            .and_then(Json::as_array)
            .and_then(|tfs| tfs.iter().find(|t| t["table"].as_str() == Some(name)))
        {
            return render_table_function(tf, lvl, pos, conds, &a);
        }
        let mut b = TableRelationBuilder::default();
        b.name(ObjectName(vec![ObjectNamePart::Identifier(qident(name))]))
            .alias(Some(table_alias(&a, &[])));
        return b.build().map_err(|e| e.to_string());
    }
    if let Some(q) = obj.get("derived") {
        let mut b = DerivedRelationBuilder::default();
        b.lateral(false)
            .subquery(Box::new(render_query(q, lvl, mapping)?))
            .alias(Some(table_alias(&a, &[])));
        let mut rel = RelationBuilder::default();
        rel.derived(b);
        return rel
            .build()
            .map_err(|e| e.to_string())?
            .ok_or_else(|| "empty derived relation".to_string());
    }
    if let Some(q) = obj.get("lateral") {
        let mut b = DerivedRelationBuilder::default();
        b.lateral(true)
            .subquery(Box::new(render_query(q, lvl + 1, mapping)?))
            .alias(Some(table_alias(&a, &[])));
        let mut rel = RelationBuilder::default();
        rel.derived(b);
        return rel
            .build()
            .map_err(|e| e.to_string())?
            .ok_or_else(|| "empty lateral relation".to_string());
    }
    if let Some(e) = obj.get("unnest") {
        if e.get("lit").and_then(Json::as_str) == Some("null") {
            let mut b = UnnestRelationBuilder::default();
            b.alias(Some(table_alias(&a, &["value"])))
                .array_exprs(vec![pg_expr("ARRAY[]::TEXT[]")?]);
            return b.build().map_err(|e| e.to_string());
        }
        let expr = render_expr(e, lvl, mapping)?;
        if obj.get("jsonbInput").and_then(Json::as_bool) == Some(true) || is_jsonb_expr(e) {
            let sql = format!(
                "SELECT CASE WHEN jsonb_typeof(_v) = 'null' THEN NULL ELSE _v END AS \"value\" \
                 FROM jsonb_array_elements(to_jsonb({expr})) AS _je(_v)"
            );
            use datafusion::sql::sqlparser::{dialect::PostgreSqlDialect, parser::Parser};
            let mut stmts = Parser::parse_sql(&PostgreSqlDialect {}, &sql).map_err(|e| e.to_string())?;
            let ast::Statement::Query(q) = stmts.remove(0) else {
                return Err("expected query for jsonb unnest".into());
            };
            return Ok(TableFactor::Derived {
                lateral: true,
                subquery: q,
                alias: Some(table_alias(&a, &[])),
                sample: None,
            });
        }
        let mut b = UnnestRelationBuilder::default();
        b.alias(Some(table_alias(&a, &["value"])))
            .array_exprs(vec![expr]);
        return b.build().map_err(|e| e.to_string());
    }
    if let Some(rt) = obj.get("recTrail") {
        let edge_table = rt["edgeTable"].as_str().ok_or("recTrail.edgeTable")?;
        let target_table = rt["targetTable"].as_str().ok_or("recTrail.targetTable")?;
        let near: Vec<&str> = rt["near"]
            .as_array()
            .ok_or("recTrail.near")?
            .iter()
            .map(|x| x.as_str().ok_or("recTrail.near elem"))
            .collect::<Result<_, _>>()?;
        let far: Vec<&str> = rt["far"]
            .as_array()
            .ok_or("recTrail.far")?
            .iter()
            .map(|x| x.as_str().ok_or("recTrail.far elem"))
            .collect::<Result<_, _>>()?;
        let edge_id: Vec<&str> = rt["edgeId"]
            .as_array()
            .ok_or("recTrail.edgeId")?
            .iter()
            .map(|x| x.as_str().ok_or("recTrail.edgeId elem"))
            .collect::<Result<_, _>>()?;
        let target_key: Vec<&str> = rt["targetKey"]
            .as_array()
            .ok_or("recTrail.targetKey")?
            .iter()
            .map(|x| x.as_str().ok_or("recTrail.targetKey elem"))
            .collect::<Result<_, _>>()?;
        let target_cols: Vec<&str> = rt["targetCols"]
            .as_array()
            .ok_or("recTrail.targetCols")?
            .iter()
            .map(|x| x.as_str().ok_or("recTrail.targetCols elem"))
            .collect::<Result<_, _>>()?;
        let min_depth = rt["minDepth"].as_u64().ok_or("recTrail.minDepth")?;
        let src_key: Vec<Expr> = rt["srcKey"]
            .as_array()
            .ok_or("recTrail.srcKey")?
            .iter()
            .map(|e| render_expr(e, lvl, mapping))
            .collect::<Result<_, _>>()?;
        let src_cols: Vec<(String, Expr)> = rt["srcCols"]
            .as_array()
            .ok_or("recTrail.srcCols")?
            .iter()
            .map(|p| {
                Ok((
                    p["name"].as_str().ok_or("recTrail.srcCols.name")?.to_owned(),
                    render_expr(&p["expr"], lvl, mapping)?,
                ))
            })
            .collect::<Result<_, String>>()?;
        let prior_ids: Vec<Vec<Expr>> = rt["priorIds"]
            .as_array()
            .ok_or("recTrail.priorIds")?
            .iter()
            .map(|xs| {
                xs.as_array()
                    .ok_or("recTrail.priorIds elem")?
                    .iter()
                    .map(|e| render_expr(e, lvl, mapping))
                    .collect::<Result<Vec<_>, String>>()
            })
            .collect::<Result<_, _>>()?;
        let key_filters: Vec<(usize, Expr)> = match rt.get("keyFilters").and_then(|v| v.as_array()) {
            Some(arr) => arr
                .iter()
                .map(|p| {
                    let idx = p["index"]
                        .as_u64()
                        .ok_or("recTrail.keyFilters.index")? as usize;
                    let expr = render_expr(&p["expr"], lvl, mapping)?;
                    Ok((idx, expr))
                })
                .collect::<Result<Vec<_>, String>>()?,
            None => Vec::new(),
        };

        let qi = |s: &str| format!("\"{}\"", s.replace('"', "\"\""));
        let col_list = target_cols
            .iter()
            .map(|c| qi(&format!("t.{c}")))
            .collect::<Vec<_>>()
            .join(", ");
        let base_proj = src_cols
            .iter()
            .map(|(n, e)| format!("{e} AS {}", qi(n)))
            .collect::<Vec<_>>()
            .join(", ");
        let mut base_conds: Vec<String> = if src_key.is_empty() {
            vec!["FALSE".to_string()]
        } else {
            src_key
                .iter()
                .map(|k| format!("({k}) IS NOT NULL"))
                .collect()
        };
        for (idx, rhs) in &key_filters {
            if let Some(sk) = src_key.get(*idx) {
                base_conds.push(format!("({sk}) = ({rhs})"));
            }
        }
        let base_where = base_conds.join(" AND ");
        let edge_id_expr = format!(
            "to_jsonb(ARRAY[{}])::TEXT",
            edge_id
                .iter()
                .map(|c| format!("(\"_e\".{})::TEXT", qi(c)))
                .collect::<Vec<_>>()
                .join(", ")
        );
        let step_proj = target_cols
            .iter()
            .map(|c| format!("\"_t\".{} AS {}", qi(c), qi(&format!("t.{c}"))))
            .collect::<Vec<_>>()
            .join(", ");
        let on_near = target_key
            .iter()
            .zip(near.iter())
            .map(|(tk, nc)| format!("\"_r\".{} = \"_e\".{}", qi(&format!("t.{tk}")), qi(nc)))
            .collect::<Vec<_>>()
            .join(" AND ");
        let on_far = far
            .iter()
            .zip(target_key.iter())
            .map(|(fc, tk)| format!("\"_e\".{} = \"_t\".{}", qi(fc), qi(tk)))
            .collect::<Vec<_>>()
            .join(" AND ");
        let mut step_where = vec![format!("NOT (({edge_id_expr}) = ANY(\"_r\".\"_visited\"))")];
        for (idx, rhs) in &key_filters {
            if let Some(nc) = near.get(*idx) {
                step_where.push(format!("\"_e\".{} = ({rhs})", qi(nc)));
            }
            if let Some(tc) = target_key.get(*idx) {
                step_where.push(format!("\"_t\".{} = ({rhs})", qi(tc)));
            }
        }
        for pid in &prior_ids {
            let eqs = edge_id
                .iter()
                .zip(pid.iter())
                .map(|(c, pe)| format!("\"_e\".{} = ({pe})", qi(c)))
                .collect::<Vec<_>>()
                .join(" AND ");
            if !eqs.is_empty() {
                step_where.push(format!("NOT ({eqs})"));
            }
        }
        let rec_sql = format!(
            "WITH RECURSIVE \"__rec\" (\"_depth\", \"_visited\", {col_list}) AS (\
             SELECT 0 AS \"_depth\", ARRAY[]::TEXT[] AS \"_visited\", {base_proj} WHERE {base_where} \
             UNION ALL \
             SELECT \"_r\".\"_depth\" + 1, \"_r\".\"_visited\" || ({edge_id_expr}), {step_proj} \
             FROM \"__rec\" AS \"_r\" \
             INNER JOIN {} AS \"_e\" ON {on_near} \
             INNER JOIN {} AS \"_t\" ON {on_far} \
             WHERE {}\
             ) SELECT {col_list} FROM \"__rec\" WHERE \"_depth\" >= {min_depth}",
            qi(edge_table),
            qi(target_table),
            step_where.join(" AND "),
        );
        use datafusion::sql::sqlparser::{dialect::PostgreSqlDialect, parser::Parser};
        let mut stmts = Parser::parse_sql(&PostgreSqlDialect {}, &rec_sql)
            .map_err(|e| format!("recTrail SQL parse error: {e} in {rec_sql}"))?;
        let Some(ast::Statement::Query(q)) = stmts.pop() else {
            return Err("recTrail did not parse as Query".into());
        };
        let mut b = DerivedRelationBuilder::default();
        b.lateral(true).subquery(q).alias(Some(table_alias(&a, &[])));
        let mut rel = RelationBuilder::default();
        rel.derived(b);
        return rel
            .build()
            .map_err(|e| e.to_string())?
            .ok_or_else(|| "empty recTrail relation".to_string());
    }
    if let Some(mt) = obj.get("magicRecTrail") {
        let edge_table = mt["edgeTable"].as_str().ok_or("magicRecTrail.edgeTable")?;
        let target_table = mt["targetTable"]
            .as_str()
            .ok_or("magicRecTrail.targetTable")?;
        let near: Vec<&str> = mt["near"]
            .as_array()
            .ok_or("magicRecTrail.near")?
            .iter()
            .map(|x| x.as_str().ok_or("magicRecTrail.near elem"))
            .collect::<Result<_, _>>()?;
        let far: Vec<&str> = mt["far"]
            .as_array()
            .ok_or("magicRecTrail.far")?
            .iter()
            .map(|x| x.as_str().ok_or("magicRecTrail.far elem"))
            .collect::<Result<_, _>>()?;
        let edge_id: Vec<&str> = mt["edgeId"]
            .as_array()
            .ok_or("magicRecTrail.edgeId")?
            .iter()
            .map(|x| x.as_str().ok_or("magicRecTrail.edgeId elem"))
            .collect::<Result<_, _>>()?;
        let target_key: Vec<&str> = mt["targetKey"]
            .as_array()
            .ok_or("magicRecTrail.targetKey")?
            .iter()
            .map(|x| x.as_str().ok_or("magicRecTrail.targetKey elem"))
            .collect::<Result<_, _>>()?;
        let target_cols: Vec<&str> = mt["targetCols"]
            .as_array()
            .ok_or("magicRecTrail.targetCols")?
            .iter()
            .map(|x| x.as_str().ok_or("magicRecTrail.targetCols elem"))
            .collect::<Result<_, _>>()?;
        let min_depth = mt["minDepth"].as_u64().ok_or("magicRecTrail.minDepth")?;
        let key_filters: Vec<(usize, Expr)> = match mt.get("keyFilters").and_then(|v| v.as_array())
        {
            Some(arr) => arr
                .iter()
                .map(|p| {
                    let idx = p["index"]
                        .as_u64()
                        .ok_or("magicRecTrail.keyFilters.index")?
                        as usize;
                    let expr = render_expr(&p["expr"], lvl, mapping)?;
                    Ok((idx, expr))
                })
                .collect::<Result<Vec<_>, String>>()?,
            None => Vec::new(),
        };

        let qi = |s: &str| format!("\"{}\"", s.replace('"', "\"\""));
        let mk_names: Vec<String> = (0..target_key.len()).map(|i| format!("__mk{i}")).collect();
        let mk_col_list = mk_names
            .iter()
            .map(|n| qi(n))
            .collect::<Vec<_>>()
            .join(", ");
        let t_col_list = target_cols
            .iter()
            .map(|c| qi(&format!("t.{c}")))
            .collect::<Vec<_>>()
            .join(", ");
        let full_col_list = format!("{mk_col_list}, {t_col_list}");
        let mk_base_proj = mk_names
            .iter()
            .map(|n| format!("\"_m\".{} AS {}", qi(n), qi(n)))
            .collect::<Vec<_>>()
            .join(", ");
        let mk_step_proj = mk_names
            .iter()
            .map(|n| format!("\"_r\".{} AS {}", qi(n), qi(n)))
            .collect::<Vec<_>>()
            .join(", ");
        let t_proj = target_cols
            .iter()
            .map(|c| format!("\"_t\".{} AS {}", qi(c), qi(&format!("t.{c}"))))
            .collect::<Vec<_>>()
            .join(", ");
        let edge_id_expr = format!(
            "to_jsonb(ARRAY[{}])::TEXT",
            edge_id
                .iter()
                .map(|c| format!("(\"_e\".{})::TEXT", qi(c)))
                .collect::<Vec<_>>()
                .join(", ")
        );
        let on_seed_near = mk_names
            .iter()
            .zip(near.iter())
            .map(|(mk, nc)| format!("\"_m\".{} = \"_e\".{}", qi(mk), qi(nc)))
            .collect::<Vec<_>>()
            .join(" AND ");
        let on_near = target_key
            .iter()
            .zip(near.iter())
            .map(|(tk, nc)| format!("\"_r\".{} = \"_e\".{}", qi(&format!("t.{tk}")), qi(nc)))
            .collect::<Vec<_>>()
            .join(" AND ");
        let on_far = far
            .iter()
            .zip(target_key.iter())
            .map(|(fc, tk)| format!("\"_e\".{} = \"_t\".{}", qi(fc), qi(tk)))
            .collect::<Vec<_>>()
            .join(" AND ");
        let mut kf_conds: Vec<String> = Vec::new();
        for (idx, rhs) in &key_filters {
            if let Some(nc) = near.get(*idx) {
                kf_conds.push(format!("\"_e\".{} = ({rhs})", qi(nc)));
            }
            if let Some(tc) = target_key.get(*idx) {
                kf_conds.push(format!("\"_t\".{} = ({rhs})", qi(tc)));
            }
        }
        let base_where_clause = if kf_conds.is_empty() {
            String::new()
        } else {
            format!(" WHERE {}", kf_conds.join(" AND "))
        };
        let mut step_where = vec![format!("NOT (({edge_id_expr}) = ANY(\"_r\".\"_visited\"))")];
        step_where.extend(kf_conds);
        let target_filters = if is_unbound_magic_source(&mt["seed"], target_table, &target_key) {
            target_seed_predicates(conds, lvl, pos, &target_cols, mapping)?
        } else {
            Vec::new()
        };
        let rec_sql = if target_filters.is_empty() {
            let seed_q = render_query(&mt["seed"], lvl, mapping)?;
            format!(
                "WITH RECURSIVE \"__rec\" (\"_depth\", \"_visited\", {full_col_list}) AS (\
             SELECT 1 AS \"_depth\", ARRAY[{edge_id_expr}] AS \"_visited\", {mk_base_proj}, {t_proj} \
             FROM ({seed_q}) AS \"_m\" \
             INNER JOIN {} AS \"_e\" ON {on_seed_near} \
             INNER JOIN {} AS \"_t\" ON {on_far}{base_where_clause} \
             UNION ALL \
             SELECT \"_r\".\"_depth\" + 1, \"_r\".\"_visited\" || ({edge_id_expr}), {mk_step_proj}, {t_proj} \
             FROM \"__rec\" AS \"_r\" \
             INNER JOIN {} AS \"_e\" ON {on_near} \
             INNER JOIN {} AS \"_t\" ON {on_far} \
             WHERE {}\
             ) SELECT {full_col_list} FROM \"__rec\" WHERE \"_depth\" >= {min_depth}",
                qi(edge_table),
                qi(target_table),
                qi(edge_table),
                qi(target_table),
                step_where.join(" AND "),
            )
        } else {
            // Reversing a trail preserves its length and edge uniqueness. Keep the terminal
            // row through every step and expose the current key as the origin at the end.
            let seed_alias = qi(&a);
            let seed_keys = target_key
                .iter()
                .map(|c| format!("{seed_alias}.{}", qi(c)))
                .collect::<Vec<_>>()
                .join(", ");
            let seed_cols = target_cols
                .iter()
                .map(|c| format!("{seed_alias}.{}", qi(c)))
                .collect::<Vec<_>>()
                .join(", ");
            let current_keys = target_key
                .iter()
                .map(|c| format!("\"_t\".{}", qi(c)))
                .collect::<Vec<_>>()
                .join(", ");
            let terminal_cols = target_cols
                .iter()
                .map(|c| format!("\"_r\".{}", qi(&format!("t.{c}"))))
                .collect::<Vec<_>>()
                .join(", ");
            let on_current = far
                .iter()
                .zip(&mk_names)
                .map(|(fc, mk)| format!("\"_e\".{} = \"_r\".{}", qi(fc), qi(mk)))
                .collect::<Vec<_>>()
                .join(" AND ");
            let on_previous = near
                .iter()
                .zip(&target_key)
                .map(|(nc, tk)| format!("\"_e\".{} = \"_t\".{}", qi(nc), qi(tk)))
                .collect::<Vec<_>>()
                .join(" AND ");
            let mut anchor_where = target_filters;
            for (idx, rhs) in &key_filters {
                if let Some(col) = target_key.get(*idx) {
                    anchor_where.push(format!("{seed_alias}.{} = ({rhs})", qi(col)));
                }
            }
            format!(
                "WITH RECURSIVE \"__rec\" (\"_depth\", \"_visited\", {full_col_list}) AS (\
                 SELECT 0, ARRAY[]::TEXT[], {seed_keys}, {seed_cols} \
                 FROM {} AS {seed_alias} WHERE {} \
                 UNION ALL \
                 SELECT \"_r\".\"_depth\" + 1, \"_r\".\"_visited\" || ({edge_id_expr}), {current_keys}, {terminal_cols} \
                 FROM \"__rec\" AS \"_r\" \
                 INNER JOIN {} AS \"_e\" ON {on_current} \
                 INNER JOIN {} AS \"_t\" ON {on_previous} \
                 WHERE {}\
                 ) SELECT {full_col_list} FROM \"__rec\" WHERE \"_depth\" >= {min_depth}",
                qi(target_table),
                anchor_where.join(" AND "),
                qi(edge_table),
                qi(target_table),
                step_where.join(" AND "),
            )
        };
        use datafusion::sql::sqlparser::{dialect::PostgreSqlDialect, parser::Parser};
        let mut stmts = Parser::parse_sql(&PostgreSqlDialect {}, &rec_sql)
            .map_err(|e| format!("magicRecTrail SQL parse error: {e} in {rec_sql}"))?;
        let Some(ast::Statement::Query(q)) = stmts.pop() else {
            return Err("magicRecTrail did not parse as Query".into());
        };
        let mut b = DerivedRelationBuilder::default();
        b.lateral(false)
            .subquery(q)
            .alias(Some(table_alias(&a, &[])));
        let mut rel = RelationBuilder::default();
        rel.derived(b);
        return rel
            .build()
            .map_err(|e| e.to_string())?
            .ok_or_else(|| "empty magicRecTrail relation".to_string());
    }
    Err(format!("unsupported FROM item: {v}"))
}

fn render_froms(
    froms: &[Json],
    lvl: usize,
    conds: &[Json],
    mapping: &Json,
) -> Result<Vec<TableWithJoins>, String> {
    if froms.is_empty() {
        return Ok(vec![]);
    }
    let mut pos = 0usize;
    let mut base: Option<TableWithJoins> = None;

    for f in froms {
        let obj = f.as_object().ok_or_else(|| format!("invalid FROM entry: {f}"))?;
        let inner = obj.get("innerJoin");
        let item = obj.get("item").or_else(|| inner.and_then(|join| join.get("item")));
        if let Some(item) = item {
            let tf = render_item(item, lvl, pos, conds, mapping)?;
            pos += 1;
            if let Some(twj) = &mut base {
                let join_operator = match inner {
                    Some(join) => {
                        let mut predicates = join["on"].as_array().ok_or("innerJoin.on")?.iter();
                        let first = predicates.next().ok_or("empty innerJoin.on")?;
                        let on = predicates.try_fold(render_expr(first, lvl, mapping)?, |and, expr| {
                            Ok::<_, String>(Expr::BinaryOp {
                                left: Box::new(and),
                                op: BinaryOperator::And,
                                right: Box::new(render_expr(expr, lvl, mapping)?),
                            })
                        })?;
                        JoinOperator::Inner(JoinConstraint::On(on))
                    }
                    None => JoinOperator::CrossJoin(JoinConstraint::None),
                };
                twj.joins.push(Join {
                    relation: tf,
                    global: false,
                    join_operator,
                });
            } else {
                if inner.is_some() {
                    return Err("an INNER JOIN needs a left relation".into());
                }
                base = Some(TableWithJoins {
                    relation: tf,
                    joins: vec![],
                });
            }
        } else if let Some(lj) = obj.get("leftJoin") {
            let items = lj["items"].as_array().ok_or("leftJoin.items")?;
            if items.is_empty() {
                return Err("empty leftJoin.items".into());
            }
            let mut lj_conds = vec![lj["on"].clone()];
            lj_conds.extend_from_slice(conds);
            let mut right_factors = Vec::with_capacity(items.len());
            for item in items {
                right_factors.push(render_item(item, lvl, pos, &lj_conds, mapping)?);
                pos += 1;
            }
            let on = render_expr(&lj["on"], lvl, mapping)?;
            let right_relation = if right_factors.len() == 1 {
                right_factors.remove(0)
            } else {
                let first = right_factors.remove(0);
                let joins = right_factors
                    .into_iter()
                    .map(|rf| Join {
                        relation: rf,
                        global: false,
                        join_operator: JoinOperator::CrossJoin(JoinConstraint::None),
                    })
                    .collect();
                TableFactor::NestedJoin {
                    table_with_joins: Box::new(TableWithJoins {
                        relation: first,
                        joins,
                    }),
                    alias: None,
                }
            };
            let twj = base.get_or_insert_with(|| TableWithJoins {
                relation: TableFactor::Derived {
                    lateral: false,
                    subquery: Box::new(
                        QueryBuilder::default()
                            .body(Box::new(SetExpr::Select(Box::new(
                                SelectBuilder::default()
                                    .projection(vec![SelectItem::UnnamedExpr(num_expr(1))])
                                    .build()
                                    .unwrap(),
                            ))))
                            .build()
                            .unwrap(),
                    ),
                    alias: Some(table_alias("_one", &[])),
                    sample: None,
                },
                joins: vec![],
            });
            twj.joins.push(Join {
                relation: right_relation,
                global: false,
                join_operator: JoinOperator::LeftOuter(JoinConstraint::On(on)),
            });
        } else {
            return Err(format!("unsupported FROM entry: {f}"));
        }
    }

    Ok(base.into_iter().collect())
}

fn render_query(v: &Json, lvl: usize, mapping: &Json) -> Result<Query, String> {
    let obj = v.as_object().ok_or_else(|| format!("invalid SQL query: {v}"))?;
    if let Some(u) = obj.get("unionAll") {
        let names = u["names"]
            .as_array()
            .ok_or("unionAll.names")?
            .iter()
            .map(|n| n.as_str().ok_or("unionAll name").map(str::to_owned))
            .collect::<Result<Vec<_>, _>>()?;
        let mut left = render_query(&u["left"], lvl, mapping)?;
        // Apply UNION ALL output column names onto the left branch.
        if let SetExpr::Select(sel) = left.body.as_mut() {
            for (item, name) in sel.projection.iter_mut().zip(names.iter()) {
                if let SelectItem::ExprWithAlias { alias, .. } = item {
                    *alias = qident(name);
                }
            }
        }
        let right = render_query(&u["right"], lvl, mapping)?;
        let wrap = |q: Query| -> Box<SetExpr> {
            if q.order_by.is_some()
                || matches!(
                    &q.limit_clause,
                    Some(ast::LimitClause::LimitOffset {
                        limit: Some(_),
                        ..
                    }) | Some(ast::LimitClause::LimitOffset {
                        offset: Some(_),
                        ..
                    })
                )
            {
                Box::new(SetExpr::Query(Box::new(q)))
            } else {
                q.body
            }
        };
        let mut qb = QueryBuilder::default();
        qb.body(Box::new(SetExpr::SetOperation {
            op: SetOperator::Union,
            set_quantifier: SetQuantifier::All,
            left: wrap(left),
            right: wrap(right),
        }));
        return qb.build().map_err(|e| e.to_string());
    }

    let distinct = obj
        .get("distinct")
        .and_then(Json::as_bool)
        .unwrap_or(false);
    let items = obj
        .get("items")
        .and_then(Json::as_array)
        .ok_or("select.items")?;
    let projection = items
        .iter()
        .map(|it| {
            let expr = render_expr(&it["expr"], lvl, mapping)?;
            let name = it["name"].as_str().ok_or("item.name")?;
            Ok(SelectItem::ExprWithAlias {
                expr,
                alias: qident(name),
            })
        })
        .collect::<Result<Vec<_>, String>>()?;

    let filters = obj
        .get("filter")
        .and_then(Json::as_array)
        .ok_or("select.filter")?;
    let froms = obj
        .get("from")
        .and_then(Json::as_array)
        .ok_or("select.from")?;
    let mut from = render_froms(froms, lvl, filters, mapping)?;
    if items.iter().any(|it| it.pointer("/expr/agg/fn").and_then(Json::as_str) == Some("collectList")) {
        let Some(TableFactor::UNNEST { with_ordinality, .. }) = from.first_mut().map(|f| &mut f.relation) else {
            return Err("ordered list collection requires a native array input".into());
        };
        *with_ordinality = true;
    }

    let mut sb = SelectBuilder::default();
    if distinct {
        sb.distinct(Some(Distinct::Distinct));
    }
    sb.projection(projection);
    for f in filters {
        sb.selection(Some(render_expr(f, lvl, mapping)?));
    }
    if let Some(grp) = obj.get("groupBy").and_then(Json::as_array) {
        let exprs = grp
            .iter()
            .map(|e| render_expr(e, lvl, mapping))
            .collect::<Result<Vec<_>, _>>()?;
        sb.group_by(GroupByExpr::Expressions(exprs, vec![]));
    }
    let mut select = sb.build().map_err(|e| e.to_string())?;
    select.from = from;
    // Unused TableWithJoinsBuilder import prevention: keep SelectBuilder clean
    let _ = TableWithJoinsBuilder::default();

    let mut qb = QueryBuilder::default();
    qb.body(Box::new(SetExpr::Select(Box::new(select))));

    if let Some(ords) = obj.get("orderBy").and_then(Json::as_array)
        && !ords.is_empty()
    {
        let order_exprs = ords
            .iter()
            .map(|k| {
                let ord = k["ordinal"].as_u64().ok_or("orderBy.ordinal")? + 1;
                let asc = match k["dir"].as_str().ok_or("orderBy.dir")? {
                    "asc" => Some(true),
                    "desc" => Some(false),
                    other => return Err(format!("unknown sort dir: {other}")),
                };
                let nulls_first = match k["nulls"].as_str().ok_or("orderBy.nulls")? {
                    "first" => Some(true),
                    "last" => Some(false),
                    "providerDefined" => None,
                    other => return Err(format!("unknown nulls order: {other}")),
                };
                Ok(OrderByExpr {
                    expr: num_expr(ord),
                    options: OrderByOptions { asc, nulls_first },
                    with_fill: None,
                })
            })
            .collect::<Result<Vec<_>, String>>()?;
        qb.order_by(OrderByKind::Expressions(order_exprs));
    }

    if let Some(lim) = obj.get("limit").and_then(Json::as_u64) {
        qb.limit(Some(num_expr(lim)));
    }
    if let Some(off) = obj.get("offset").and_then(Json::as_u64)
        && off > 0
    {
        qb.offset(Some(Offset {
            value: num_expr(off),
            rows: OffsetRows::None,
        }));
    }

    qb.build().map_err(|e| e.to_string())
}

/// Render Lean's SQL IR JSON into PostgreSQL SQL text via DataFusion's `sqlparser` AST.
pub fn render(query: &Json, mapping: &Json) -> Result<String, String> {
    let ast = render_query(query, 0, mapping)?;
    let compact = ast.to_string();
    // sqlparser can indent a newline inside a quoted value or identifier.
    // Compact rendering only contains newlines supplied by the query itself.
    if compact.contains('\n') {
        return Ok(compact);
    }
    Ok(format!("{ast:#}"))
}
