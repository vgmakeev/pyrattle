//! Bind the pinned elaborator and main AnTT kernel. No process-global CLI state.
mod schema;

// Compile the parser used by the pinned compiler's AnTT facade directly.
#[path = "../../reference/rattle/rattle/compiler/antt-facade/src/parsed.rs"]
mod parsed;
#[allow(dead_code)]
#[path = "../../reference/rattle/rattle/compiler/antt-facade/src/product.rs"]
mod product;
#[path = "../../reference/rattle/rattle/compiler/antt-facade/src/stacks.rs"]
mod stacks;

#[pyfunction]
fn parsed_term(text: &str) -> Vec<(u32, String, u32, u32)> {
    let tree = parsed::Parsed::new(text);
    stacks::end_parsers();
    (0..tree.count())
        .map(|i| {
            (
                tree.kind(i),
                tree.name(i).to_owned(),
                tree.first(i),
                tree.child_count(i),
            )
        })
        .collect()
}

use antt_elab::session::{CheckOptions, Checked, Status, trust_over, try_check_path};
use antt_terms::native::{NativeRegistry, NativeSet};
use pyo3::{exceptions::PyRuntimeError, prelude::*};
use serde_json::{Value, json};
use std::path::PathBuf;

fn summary(checked: &Checked, text: &str) -> String {
    let axioms = checked.axioms_rested_on();
    let trust = trust_over(&checked.globals, &checked.table, &axioms);
    let holes = checked.hole_counts();
    let declarations: Vec<_> = checked
        .decls
        .iter()
        .map(|d| {
            let errors: Vec<_> = d
                .errors
                .iter()
                .map(|e| json!({"finding":e.render(text)}))
                .collect();
            json!({
                "name": d.name, "status": d.status.name(),
                "kernel_checked": d.status == Status::Admitted && !d.reused,
                "assumed": d.assumed, "errors": errors,
                "depends_on_holes": d.depends_on_holes, "depends_on_axioms": d.depends_on_axioms
            })
        })
        .collect();
    let names = |values: &[std::sync::Arc<str>]| -> Value {
        json!(values.iter().map(|s| s.as_ref()).collect::<Vec<_>>())
    };
    json!({
        "verdict": checked.verdict().name(),
        "caught": checked.all_caught().len(),
        "stopped": checked.stopped.as_ref().map(|e| e.render(text)),
        "axioms": axioms.len(),
        "trust": {"assumed":names(&trust.assumed), "on_trust": names(&trust.on_trust),
            "withheld":names(&trust.withheld), "extensions":trust.native_extensions},
        "holes": {"goals": holes.goals, "declarations": holes.declarations},
        "declarations":declarations
    })
    .to_string()
}

fn run(
    py: Python<'_>,
    path: PathBuf,
    text: String,
    name: Option<String>,
    cache: Option<PathBuf>,
) -> PyResult<String> {
    py.detach(move || {
        // Large recursive proofs must not use the Python thread's stack.
        antt_terms::with_large_stack(move |stack| {
            let mut options = CheckOptions::on(stack);
            options.natives = NativeSet::none_of(NativeRegistry::new(antt_native::ALL));
            options.cache = cache.map(|dir| antt_elab::session::Cache { dir, threads: 1 });
            options.for_a_report = name.is_none();
            options.no_advice = true;
            options.shows_goals = |_, _| false;
            if name.is_some() {
                let bytes = match std::env::var("PYRATTLE_ANTT_NORMAL_FORM_BYTES") {
                    Ok(value) => value
                        .parse::<u64>()
                        .map_err(|_| "invalid PYRATTLE_ANTT_NORMAL_FORM_BYTES".to_string())?,
                    Err(_) => 3 << 30,
                };
                options.limits = options
                    .limits
                    .with_max_steps(20_000_000_000)
                    .with_max_bytes(bytes);
            }
            let checked = try_check_path(&path, &text, options).map_err(|e| e.to_string())?;
            if let Some(name) = name {
                if checked.verdict().name() != "accepted" || !checked.all_caught().is_empty() {
                    return Err(summary(&checked, &text));
                }
                return checked.normal_form(&name).map_err(|e| format!("{e:?}"));
            }
            Ok(summary(&checked, &text))
        })
    })
    .map_err(PyRuntimeError::new_err)
}

#[pyfunction]
fn report(py: Python<'_>, path: PathBuf, text: String) -> PyResult<String> {
    run(py, path, text, None, None)
}

#[pyfunction(signature=(path,text,name,*,cache=None))]
fn normal_form(
    py: Python<'_>,
    path: PathBuf,
    text: String,
    name: String,
    cache: Option<PathBuf>,
) -> PyResult<String> {
    run(py, path, text, Some(name), cache)
}

#[pymodule]
fn _pyrattle_antt(m: &Bound<'_, PyModule>) -> PyResult<()> {
    m.add_function(wrap_pyfunction!(parsed_term, m)?)?;
    m.add_function(wrap_pyfunction!(schema::declarations, m)?)?;
    m.add_function(wrap_pyfunction!(report, m)?)?;
    m.add_function(wrap_pyfunction!(normal_form, m)?)?;
    Ok(())
}
