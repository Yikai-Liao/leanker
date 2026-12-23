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
            receipt.contains("\"guard_elision_authorized\":true"),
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
