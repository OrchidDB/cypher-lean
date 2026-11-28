mod cypherast;
mod graphir;
mod sqlrender;

use serde::Deserialize;
use serde_json::{Value, json};
use std::{
    env,
    ffi::{CStr, CString, c_char, c_int},
    fs,
    io::{self, Read, Write},
    sync::OnceLock,
};

#[derive(Deserialize)]
struct Response {
    query: Value,
}

unsafe extern "C" {
    fn orchid_runtime_init() -> c_int;
    fn orchid_compile_text(input: *const c_char) -> *mut c_char;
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

fn run_lean(request: &Value) -> Result<Value, String> {
    static READY: OnceLock<bool> = OnceLock::new();
    if !READY.get_or_init(|| unsafe { orchid_runtime_init() != 0 }) {
        return Err("Lean runtime initialization failed".into());
    }
    let text = CString::new(request.to_string()).map_err(|e| e.to_string())?;
    let ptr = unsafe { orchid_compile_text(text.as_ptr()) };
    if ptr.is_null() {
        return Err("Lean response allocation failed".into());
    }
    let result = serde_json::from_slice::<Value>(unsafe { CStr::from_ptr(ptr) }.to_bytes());
    unsafe { orchid_release_text(ptr) };
    let value = result.map_err(|e| e.to_string())?;
    if let Some(error) = value["error"].as_str() {
        return Err(error.to_owned());
    }
    Ok(value)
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
    let (mapping_file, emit) = match args.as_slice() {
        [mapping] => (mapping, "ir"),
        [mapping, flag, emit] if flag == "--emit" => (mapping, emit.as_str()),
        _ => {
            return Err(
                "usage: cypher-lean MAPPING.json [--emit explain|graph|ir|sql] < query.cypher"
                    .into(),
            );
        }
    };
    if !matches!(emit, "explain" | "graph" | "ir" | "sql") {
        return Err(format!("unknown output format {emit}"));
    }
    let mapping: Value =
        serde_json::from_slice(&fs::read(mapping_file).map_err(|e| e.to_string())?)
            .map_err(|e| e.to_string())?;
    let mut text = String::new();
    io::stdin()
        .read_to_string(&mut text)
        .map_err(|e| e.to_string())?;
    // OrchidDB's own frontend: parse, bind, analyze, and plan into Graph IR.
    let plan = orchiddb::language::cypher::preparation::prepare(&text, &Default::default(), None)
        .map_err(|e| e.to_string())?;
    if emit == "explain" {
        let rendered = format!("{}\n{:#?}", orchiddb::ir::plan::explain(&plan), plan.root);
        return writeln!(io::stdout().lock(), "{rendered}").map_err(|e| e.to_string());
    }
    let graph = graphir::plan(&plan)?;
    if emit == "graph" {
        let rendered = serde_json::to_string_pretty(&graph).map_err(|e| e.to_string())?;
        return writeln!(io::stdout().lock(), "{rendered}").map_err(|e| e.to_string());
    }
    let response: Response =
        serde_json::from_value(run_lean(&json!({ "plan": graph, "mapping": mapping }))?)
            .map_err(|e| e.to_string())?;
    let rendered = if emit == "sql" {
        sqlrender::render(&response.query)?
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
