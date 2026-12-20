//! Extract the declarations from the same parser that reads the reference language.
use antt_elab::cst::{ConDecl, Decl, FieldDecl};
use antt_elab::token::TokIx;
use pyo3::{exceptions::PyValueError, prelude::*};
use serde_json::json;

#[pyfunction]
pub fn declarations(py: Python<'_>, text: String) -> PyResult<String> {
    py.detach(move || {
        antt_terms::with_large_stack(move |stack| {
            let (tokens, tree) =
                antt_elab::parse_file(&text, stack).map_err(|err| err.render(&text))?;
            let word = |t| tokens.text(&text, t);
            let signature = |expr| {
                let (first, last) = tree.expr_toks(expr);
                (first.0..=last.0)
                    .map(|i| word(TokIx(i)))
                    .collect::<Vec<_>>()
            };
            let mut rows = Vec::new();
            for decl in &tree.decls {
                match decl {
                    Decl::Data(data) => {
                        if !data.params.is_empty() || data.levels.is_some() {
                            return Err(format!("parameterized data {}", word(data.name)));
                        }
                        let mut variants = Vec::new();
                        for entry in &data.cons.items {
                            if let ConDecl::Con { names, ty, .. } = entry {
                                let ty = signature(*ty);
                                for name in names {
                                    variants.push((word(*name), ty.clone()));
                                }
                            }
                        }
                        rows.push(json!(["data", word(data.name), variants]));
                    }
                    Decl::Record(record) => {
                        if !record.params.is_empty() || record.levels.is_some() {
                            return Err(format!("parameterized record {}", word(record.name)));
                        }
                        let mut fields = Vec::new();
                        for entry in &record.fields.items {
                            if let FieldDecl::Field {
                                name, ty, alias, ..
                            } = entry
                            {
                                if alias.is_some() {
                                    return Err(format!("aliased field {}", word(*name)));
                                }
                                fields.push((word(*name), signature(*ty)));
                            }
                        }
                        rows.push(json!(["record", word(record.name), fields]));
                    }
                    Decl::Def { lhs, body, .. } if signature(*body) == ["ℕ"] => {
                        let name = signature(*lhs);
                        if let [id] = name.as_slice() {
                            rows.push(json!(["alias", id, "ℕ"]));
                        }
                    }
                    _ => {}
                }
            }
            Ok(json!(rows).to_string())
        })
    })
    .map_err(PyValueError::new_err)
}
