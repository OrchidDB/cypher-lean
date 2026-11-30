mod comprehension;
mod cypherast;
mod graphir;
mod sqlrender;

use arrow::datatypes::DataType;
use datafusion::common::{DFSchema, Result as DfResult};
use datafusion::logical_expr::Expr as DfExpr;
use orchiddb::ir::functions::{FunctionKind, FunctionOverload, OperatorTable, with_operator_table};
use serde::Deserialize;
use serde_json::{Value, json};
use std::{
    collections::HashMap,
    env,
    ffi::{CStr, CString, c_char, c_int},
    fs,
    io::{self, Read, Write},
    sync::{Arc, OnceLock},
};

struct MappingOperatorTable {
    overloads: HashMap<String, Vec<FunctionOverload>>,
    return_types: HashMap<(String, usize), DataType>,
}

fn mapping_ty_to_arrow(ty: &Value) -> DataType {
    match ty.as_str() {
        Some("int64") => DataType::Int64,
        Some("double") => DataType::Float64,
        Some("decimal12_2") => DataType::Decimal128(12, 2),
        Some("text") => DataType::Utf8,
        Some("boolean") => DataType::Boolean,
        Some("date") => DataType::Date32,
        Some("timestamp") => DataType::Timestamp(arrow::datatypes::TimeUnit::Microsecond, None),
        _ => DataType::Utf8,
    }
}

impl MappingOperatorTable {
    fn from_mapping(mapping: &Value) -> Self {
        let mut overloads: HashMap<String, Vec<FunctionOverload>> = HashMap::new();
        let mut return_types = HashMap::new();
        if let Some(fns) = mapping.get("functions").and_then(Value::as_array) {
            for f in fns {
                let Some(name) = f.get("name").and_then(Value::as_str) else { continue };
                let lo = name.to_ascii_lowercase();
                let arg_types = f
                    .get("argTypes")
                    .and_then(Value::as_array)
                    .cloned()
                    .unwrap_or_default();
                let ret = f
                    .get("returnType")
                    .map(mapping_ty_to_arrow)
                    .unwrap_or(DataType::Utf8);
                return_types.insert((lo.clone(), arg_types.len()), ret);
                overloads.entry(lo.clone()).or_default().push(FunctionOverload {
                    name: lo,
                    kind: FunctionKind::Scalar,
                    parameter_types: arg_types
                        .iter()
                        .map(|t| t.as_str().unwrap_or("text").to_owned())
                        .collect(),
                    varargs: None,
                    return_type: f.get("returnType").and_then(Value::as_str).map(str::to_owned),
                    stability: Some("CONSISTENT".to_owned()),
                });
            }
        }
        Self { overloads, return_types }
    }
}

impl OperatorTable for MappingOperatorTable {
    fn engine(&self) -> &str {
        "postgres"
    }
    fn overloads(&self, name: &str) -> &[FunctionOverload] {
        self.overloads
            .get(&name.to_ascii_lowercase())
            .map(Vec::as_slice)
            .unwrap_or(&[])
    }
    fn bind(&self, name: &str, _kind: FunctionKind, args: &[DfExpr], _schema: &DFSchema) -> DfResult<DataType> {
        Ok(self
            .return_types
            .get(&(name.to_ascii_lowercase(), args.len()))
            .cloned()
            .unwrap_or(DataType::Utf8))
    }
}

#[derive(Deserialize)]
struct Response {
    query: Value,
}

unsafe extern "C" {
    fn orchid_runtime_init() -> c_int;
    fn orchid_compile_text(input: *const c_char) -> *mut c_char;
    fn orchid_compile_cypher_text(input: *const c_char) -> *mut c_char;
    fn orchid_release_text(output: *mut c_char);
    fn orchid_spec_text(input: *const c_char) -> *mut c_char;
}

fn lean_call(f: unsafe extern "C" fn(*const c_char) -> *mut c_char, request: &Value) -> Result<Value, String> {
    static READY: OnceLock<bool> = OnceLock::new();
    if !READY.get_or_init(|| unsafe { orchid_runtime_init() != 0 }) {
        return Err("Lean runtime initialization failed".into());
    }
    let text = CString::new(request.to_string()).map_err(|e| e.to_string())?;
    let ptr = unsafe { f(text.as_ptr()) };
    if ptr.is_null() {
        return Err("Lean response allocation failed".into());
    }
    let result = serde_json::from_slice::<Value>(unsafe { CStr::from_ptr(ptr) }.to_bytes());
    unsafe { orchid_release_text(ptr) };
    result.map_err(|e| e.to_string())
}

/// One TCK scenario through the Lean specification: setup and query text are
/// parsed by OrchidDB's parser and evaluated by `Cypher.Run.specRun`.
fn spec_scenario(msg: &Value) -> Value {
    let parse = |text: &Value| -> Result<Value, String> {
        cypherast::parse(text.as_str().ok_or("query text must be a string")?)
    };
    let setup = match msg["setup"].as_array().cloned().unwrap_or_default().iter().map(parse)
        .collect::<Result<Vec<_>, String>>() {
        Ok(s) => s,
        Err(e) => return json!({"setup_error": e}),
    };
    let query = match parse(&msg["query"]) {
        Ok(q) => q,
        Err(e) => return json!({"parse_error": e}),
    };
    let request = json!({"setup": setup, "query": query, "params": msg["params"],
        "procedures": msg["procedures"]});
    lean_call(orchid_spec_text, &request).unwrap_or_else(|e| json!({"error": e}))
}

/// JSON lines on stdin: `{"op": "scenario", …}` → one JSON line on stdout.
fn spec_server() -> Result<(), String> {
    let stdin = io::stdin();
    let mut out = io::stdout().lock();
    for line in stdin.lines() {
        let line = line.map_err(|e| e.to_string())?;
        if line.trim().is_empty() {
            continue;
        }
        let msg: Value = serde_json::from_str(&line).map_err(|e| e.to_string())?;
        let reply = match msg["op"].as_str() {
            Some("scenario") => spec_scenario(&msg),
            Some("ast") => cypherast::parse(msg["query"].as_str().unwrap_or(""))
                .map(|a| json!({"ast": a})).unwrap_or_else(|e| json!({"parse_error": e})),
            _ => json!({"error": "unknown op"}),
        };
        writeln!(out, "{reply}").map_err(|e| e.to_string())?;
        out.flush().map_err(|e| e.to_string())?;
    }
    Ok(())
}

fn run_lean_call(f: unsafe extern "C" fn(*const c_char) -> *mut c_char, request: &Value) -> Result<Value, String> {
    let value = lean_call(f, request)?;
    if let Some(error) = value["error"].as_str() {
        return Err(error.to_owned());
    }
    Ok(value)
}

fn run_lean(request: &Value) -> Result<Value, String> {
    run_lean_call(orchid_compile_text, request)
}

fn run_lean_cypher(request: &Value) -> Result<Value, String> {
    run_lean_call(orchid_compile_cypher_text, request)
}

fn json_to_ir_value(v: &Value) -> orchiddb::ir::value::Value {
    use orchiddb::ir::value::Value as IrVal;
    match v {
        Value::Null => IrVal::Null,
        Value::Bool(b) => IrVal::Bool(*b),
        Value::Number(n) => {
            if let Some(i) = n.as_i64() {
                IrVal::Int(i)
            } else {
                IrVal::Float(n.as_f64().unwrap_or(0.0))
            }
        }
        Value::String(s) => IrVal::String(s.clone()),
        Value::Array(xs) => IrVal::List(xs.iter().map(json_to_ir_value).collect()),
        Value::Object(m) => {
            if m.len() == 1 {
                if let Some(s) = m.get("$date").and_then(Value::as_str) {
                    if let Ok(tv) = orchiddb::ir::temporal::parse("date", s) {
                        return IrVal::Temporal(tv);
                    }
                }
                if let Some(s) = m.get("$datetime").and_then(Value::as_str) {
                    let kind = if s.ends_with('Z') || s.contains('[') { "datetime" } else { "localdatetime" };
                    if let Ok(tv) = orchiddb::ir::temporal::parse(kind, s) {
                        return IrVal::Temporal(tv);
                    }
                }
            }
            IrVal::Map(
                m.iter()
                    .map(|(k, val)| (k.clone(), json_to_ir_value(val)))
                    .collect(),
            )
        }
    }
}

fn run() -> Result<(), String> {
    let args = env::args().skip(1).collect::<Vec<_>>();
    if args.first().map(String::as_str) == Some("--spec-server") {
        // Deep Cypher expressions recurse deeply in both the parser and Lean.
        return std::thread::Builder::new()
            .stack_size(1 << 30)
            .spawn(spec_server)
            .map_err(|e| e.to_string())?
            .join()
            .map_err(|_| "spec server panicked".to_string())?;
    }
    if args.is_empty() {
        return Err(
            "usage: cypher-lean MAPPING.json [--lean-frontend] [--emit ast|explain|graph|ir|sql] [--params JSON] < query.cypher"
                .into(),
        );
    }
    let mapping_file = &args[0];
    let mut emit = "ir";
    let mut lean_frontend = false;
    let mut params_map: std::collections::BTreeMap<String, orchiddb::ir::value::Value> =
        Default::default();
    let mut i = 1;
    while i < args.len() {
        match args[i].as_str() {
            "--lean-frontend" => {
                lean_frontend = true;
            }
            "--emit" => {
                i += 1;
                emit = args.get(i).map(String::as_str).ok_or("missing value for --emit")?;
            }
            "--params" => {
                i += 1;
                let raw = args.get(i).ok_or("missing value for --params")?;
                let parsed: Value = serde_json::from_str(raw).map_err(|e| e.to_string())?;
                let obj = parsed.as_object().ok_or("--params must be a JSON object")?;
                for (k, v) in obj {
                    params_map.insert(k.clone(), json_to_ir_value(v));
                }
            }
            other => return Err(format!("unknown argument {other}")),
        }
        i += 1;
    }
    if !matches!(emit, "ast" | "explain" | "graph" | "ir" | "sql") {
        return Err(format!("unknown output format {emit}"));
    }
    let mapping: Value =
        serde_json::from_slice(&fs::read(mapping_file).map_err(|e| e.to_string())?)
            .map_err(|e| e.to_string())?;
    let mut text = String::new();
    io::stdin()
        .read_to_string(&mut text)
        .map_err(|e| e.to_string())?;
    if emit == "ast" {
        let ast = cypherast::parse(&text)?;
        let rendered = serde_json::to_string_pretty(&ast).map_err(|e| e.to_string())?;
        return writeln!(io::stdout().lock(), "{rendered}").map_err(|e| e.to_string());
    }
    if lean_frontend {
        if !matches!(emit, "ir" | "sql") {
            return Err(format!("--lean-frontend only supports --emit ir|sql (got {emit})"));
        }
        let ast = cypherast::parse(&text)?;
        let response: Response =
            serde_json::from_value(run_lean_cypher(&json!({ "query": ast, "mapping": mapping }))?)
                .map_err(|e| e.to_string())?;
        let rendered = if emit == "sql" {
            sqlrender::render(&response.query, &mapping)?
        } else {
            serde_json::to_string_pretty(&response.query).map_err(|e| e.to_string())?
        };
        return writeln!(io::stdout().lock(), "{rendered}").map_err(|e| e.to_string());
    }
    // OrchidDB's own frontend: parse, bind, analyze, and plan into Graph IR,
    // with any mapping-declared PostgreSQL functions registered in the operator table.
    let op_table = Arc::new(MappingOperatorTable::from_mapping(&mapping));
    let plan = with_operator_table(op_table, || {
        orchiddb::language::cypher::preparation::prepare(&text, &params_map, None)
    })
    .map_err(|e| e.to_string())?;
    if emit == "explain" {
        let rendered = format!("{}\n{:#?}", orchiddb::ir::plan::explain(&plan), plan.root);
        return writeln!(io::stdout().lock(), "{rendered}").map_err(|e| e.to_string());
    }
    let mut graph = graphir::plan(&plan)?;
    if emit == "graph" {
        let rendered = serde_json::to_string_pretty(&graph).map_err(|e| e.to_string())?;
        return writeln!(io::stdout().lock(), "{rendered}").map_err(|e| e.to_string());
    }
    graphir::elide_disjoint_match_histories(&mut graph);
    let response: Response =
        serde_json::from_value(run_lean(&json!({ "plan": graph, "mapping": mapping }))?)
            .map_err(|e| e.to_string())?;
    let rendered = if emit == "sql" {
        sqlrender::render(&response.query, &mapping)?
    } else {
        serde_json::to_string_pretty(&response.query).map_err(|e| e.to_string())?
    };
    writeln!(io::stdout().lock(), "{rendered}").map_err(|e| e.to_string())
}

fn main() -> std::process::ExitCode {
    match run() {
        Ok(()) => std::process::ExitCode::SUCCESS,
        Err(message) => {
            eprintln!("{message}");
            std::process::ExitCode::FAILURE
        }
    }
}
