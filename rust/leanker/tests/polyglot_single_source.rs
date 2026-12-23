// SPDX-License-Identifier: BSD-2-Clause
#![forbid(unsafe_code)]

fn quote(s: &str) -> String {
    format!(
        "\"{}\"",
        s.replace('\\', "\\\\")
            .replace('"', "\\\"")
            .replace('\n', "\\n")
    )
}
fn verify(language: &str, source: &str, mode: &str) -> String {
    leanker::driver::run_json_cmd(&format!(
        "{{\"cmd\":\"verify_polyglot\",\"language\":{},\"source\":{},\"assurance_level\":{}}}",
        quote(language),
        quote(source),
        quote(mode)
    ))
}
const PY: &str = "def identity(x: int) -> int:\n    lk.ensures(result == x)\n    return x\n";
#[test]
fn direct_sources_are_kernel_admitted() {
    for (language, source) in [
        ("python", PY),
        (
            "rust",
            "/// @ensures: result == x\nfn identity(x: i64) -> i64 { x }",
        ),
        (
            "cpp",
            "// @ensures: result == x\nint identity(int x) { return x; }",
        ),
    ] {
        let receipt = verify(language, source, "prove");
        assert!(receipt.contains("\"kernel_admitted\":true"), "{receipt}");
        assert!(
            receipt.contains("\"guard_elision_authorized\":false"),
            "{receipt}"
        );
    }
}
#[test]
fn positive_guard_primir_is_kernel_admitted() {
    let source = "def guarded_id(x: int) -> int:\n    lk.given(x >= 1)\n    lk.ensures(result == x)\n    return x\n";
    let request = format!(
        "{{\"cmd\":\"verify_polyglot\",\"language\":\"python\",\"source\":{},\"primir_json\":{},\"assurance_level\":\"prove\"}}",
        quote(source),
        quote(
            r#"{"flat_ssa":[{"id":1,"op":"constant","rep":"u64","value":"x"},{"id":2,"op":"constant","rep":"u64","value":"1"},{"id":3,"op":"compare","rep":"bool_","args":[1,2],"operator":">="},{"id":4,"op":"guard_pred","rep":"bool_","args":[3]},{"id":5,"op":"constant","rep":"u64","value":"x"}]}"#
        )
    );
    let receipt = leanker::driver::run_json_cmd(&request);
    assert!(receipt.contains("\"kernel_admitted\":true"), "{receipt}");
    assert!(
        receipt.contains("\"guard_elision_authorized\":true"),
        "{receipt}"
    );
}
#[test]
fn primir_underflow_and_out_of_order_ids_fail_closed() {
    let underflow = r#"{"flat_ssa":[{"id":1,"op":"constant","rep":"u8","value":"0 - 1"}]}"#;
    let out_of_order = r#"{"flat_ssa":[{"id":100,"op":"constant","rep":"u64","value":"x"},{"id":1,"op":"constant","rep":"u64","value":"0"}]}"#;
    for ir in [underflow, out_of_order] {
        let request = format!(
            "{{\"cmd\":\"verify_polyglot\",\"language\":\"python\",\"source\":{},\"primir_json\":{},\"assurance_level\":\"prove\"}}",
            quote(PY),
            quote(ir)
        );
        let receipt = leanker::driver::run_json_cmd(&request);
        assert!(
            !receipt.contains("\"guard_elision_authorized\":true"),
            "{receipt}"
        );
    }
}
#[test]
fn python_primir_is_validated_and_bound() {
    let request = format!(
        "{{\"cmd\":\"verify_polyglot\",\"language\":\"python\",\"source\":{},\"primir_json\":{},\"assurance_level\":\"prove\"}}",
        quote(PY),
        quote(r#"{"flat_ssa":[{"id":1,"op":"constant","rep":"u64","value":"x"}]}"#)
    );
    let receipt = leanker::driver::run_json_cmd(&request);
    assert!(receipt.contains("\"kernel_admitted\":true"), "{receipt}");
    let malformed = format!(
        "{{\"cmd\":\"verify_polyglot\",\"language\":\"python\",\"source\":{},\"primir_json\":{},\"assurance_level\":\"prove\"}}",
        quote(PY),
        quote(r#"{"flat_ssa":[{"id":1,"op":"mystery","rep":"u64"}]}"#)
    );
    let error = leanker::driver::run_json_cmd(&malformed);
    assert!(error.contains("unknown PrimIR op"), "{error}");
}
#[test]
fn false_postcondition_and_modes_cannot_authorize() {
    let receipt = verify(
        "python",
        &PY.replace("result == x", "result == x + 1"),
        "prove",
    );
    assert!(receipt.contains("\"kernel_admitted\":false"), "{receipt}");
    for mode in ["instance", "concolic"] {
        assert!(verify("python", PY, mode).contains("\"guard_elision_authorized\":false"));
    }
}
#[test]
fn empty_guard_set_does_not_authorize_elision() {
    let receipt = verify("python", PY, "prove");
    assert!(receipt.contains("\"kernel_admitted\":true"), "{receipt}");
    assert!(
        receipt.contains("\"guard_elision_authorized\":false"),
        "{receipt}"
    );
    assert!(receipt.contains("\"diagnostics\":[]"), "{receipt}");
}
#[test]
fn source_underflow_is_rejected() {
    let source = "def f() -> int:\n    lk.ensures(result == 0)\n    return 0 - 1\n";
    let receipt = verify("python", source, "prove");
    assert!(receipt.contains("\"ok\":false"), "{receipt}");
}
#[test]
fn fixed_width_overflow_and_ssa_exhaustion_fail_closed() {
    let source = "def f(x: int) -> int:\n    lk.given(x <= 254)\n    lk.ensures(result == x)\n    return x\n";
    for (first, admitted) in [("255", false), ("x", true)] {
        let (left, right, op) = if admitted { (1, 1, "==") } else { (3, 4, ">") };
        let ir = format!(
            r#"{{"flat_ssa":[{{"id":1,"op":"constant","rep":"u8","value":"{first}"}},{{"id":2,"op":"constant","rep":"u8","value":"1"}},{{"id":3,"op":"binary","rep":"u8","args":[1,2],"operator":"+"}},{{"id":4,"op":"constant","rep":"u8","value":"0"}},{{"id":5,"op":"compare","rep":"bool_","args":[{left},{right}],"operator":"{op}"}},{{"id":6,"op":"guard_pred","rep":"bool_","args":[5]}},{{"id":7,"op":"constant","rep":"u8","value":"x"}}]}}"#
        );
        let request = format!(
            "{{\"cmd\":\"verify_polyglot\",\"language\":\"python\",\"source\":{},\"primir_json\":{},\"assurance_level\":\"prove\"}}",
            quote(source),
            quote(&ir)
        );
        let receipt = leanker::driver::run_json_cmd(&request);
        assert!(
            receipt.contains(&format!("\"kernel_admitted\":{admitted}")),
            "{receipt}"
        );
        assert!(
            receipt.contains(&format!("\"guard_elision_authorized\":{admitted}")),
            "{receipt}"
        );
    }
    let ir = r#"{"flat_ssa":[{"id":18446744073709551615,"op":"constant","rep":"u8","value":"0"},{"id":1,"op":"constant","rep":"u8","value":"0"}]}"#;
    let request = format!(
        "{{\"cmd\":\"verify_polyglot\",\"language\":\"python\",\"source\":{},\"primir_json\":{},\"assurance_level\":\"prove\"}}",
        quote(source),
        quote(ir)
    );
    assert!(leanker::driver::run_json_cmd(&request).contains("SSA id overflow after u64::MAX"));
}

#[test]
fn unsupported_source_fails_closed() {
    for (lang, source) in [
        ("python", "def f(x: int):\n    while True:\n        pass\n"),
        ("rust", "fn f(x: f64) -> f64 { x }"),
        ("cpp", "int f(int x) { while (true) {} return x; }"),
    ] {
        let receipt = verify(lang, source, "prove");
        assert!(receipt.contains("\"ok\":false"), "{receipt}");
    }
}
