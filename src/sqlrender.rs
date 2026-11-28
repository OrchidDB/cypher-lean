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
    if let Some(c) = obj.get("cmp") {
        let op_str = c["op"].as_str().ok_or("cmp.op")?;
        let lhs = render_expr(&c["a"], lvl, mapping)?;
        let rhs = render_expr(&c["b"], lvl, mapping)?;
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
        let op = match a["op"].as_str().ok_or("arith.op")? {
            "add" => BinaryOperator::Plus,
            "sub" => BinaryOperator::Minus,
            "mul" => BinaryOperator::Multiply,
            "div" => BinaryOperator::Divide,
            "mod" => BinaryOperator::Modulo,
            "pow" => BinaryOperator::PGExp,
            other => return Err(format!("unknown arith op: {other}")),
        };
        return Ok(Expr::Nested(Box::new(Expr::BinaryOp {
            left: Box::new(render_expr(&a["a"], lvl, mapping)?),
            op,
            right: Box::new(render_expr(&a["b"], lvl, mapping)?),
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
        return Ok(fn_call("CARDINALITY", vec![render_expr(e, lvl, mapping)?], false, None));
    }
    if let Some(e) = obj.get("abs") {
        return Ok(fn_call("ABS", vec![render_expr(e, lvl, mapping)?], false, None));
    }
    if let Some(sp) = obj.get("strPred") {
        let a = render_expr(&sp["a"], lvl, mapping)?;
        let b = render_expr(&sp["b"], lvl, mapping)?;
        return Ok(match sp["op"].as_str().ok_or("strPred.op")? {
            "startsWith" => fn_call("STARTS_WITH", vec![a, b], false, None),
            "endsWith" => Expr::Nested(Box::new(Expr::BinaryOp {
                left: Box::new(fn_call(
                    "RIGHT",
                    vec![a, fn_call("CHAR_LENGTH", vec![b.clone()], false, None)],
                    false,
                    None,
                )),
                op: BinaryOperator::Eq,
                right: Box::new(b),
            })),
            "contains" => Expr::Nested(Box::new(Expr::BinaryOp {
                left: Box::new(fn_call("STRPOS", vec![a, b], false, None)),
                op: BinaryOperator::Gt,
                right: Box::new(num_expr(0)),
            })),
            other => return Err(format!("unknown strPred op: {other}")),
        });
    }
    if let Some(f) = obj.get("fn") {
        let name = f["name"].as_str().ok_or("fn.name")?;
        let args = f["args"]
            .as_array()
            .ok_or("fn.args")?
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
            ("reverse", [a]) => fn_call("REVERSE", vec![a.clone()], false, None),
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
            "collect" => {
                let agg = fn_call(
                    "ARRAY_AGG",
                    vec![arg.clone()],
                    false,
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

fn is_array_expr(v: &Json) -> bool {
    let Some(obj) = v.as_object() else {
        return false;
    };
    if obj.contains_key("array") {
        return true;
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
        return a.get("fn").and_then(Json::as_str) == Some("collect");
    }
    false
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
        let mut b = UnnestRelationBuilder::default();
        b.alias(Some(table_alias(&a, &["value"])))
            .array_exprs(vec![render_expr(e, lvl, mapping)?]);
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
        let base_where = if src_key.is_empty() {
            "FALSE".to_string()
        } else {
            src_key
                .iter()
                .map(|k| format!("({k}) IS NOT NULL"))
                .collect::<Vec<_>>()
                .join(" AND ")
        };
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
        if let Some(item) = obj.get("item") {
            let tf = render_item(item, lvl, pos, conds, mapping)?;
            pos += 1;
            match &mut base {
                None => {
                    base = Some(TableWithJoins {
                        relation: tf,
                        joins: vec![],
                    });
                }
                Some(twj) => {
                    twj.joins.push(Join {
                        relation: tf,
                        global: false,
                        join_operator: JoinOperator::CrossJoin(JoinConstraint::None),
                    });
                }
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
    let from = render_froms(froms, lvl, filters, mapping)?;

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
    Ok(ast.to_string())
}
