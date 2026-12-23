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
        receipt.contains("\"correspondence_tier\":\"formal_compiler_ir\""),
        "{receipt}"
    );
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
fn native_ast_positive_cases() {
    for (lang, source) in [
        (
            "rust",
            "#[lk::ensures(result == x)] fn f(x: u8, flag: bool) -> u8 { if flag { return x; } else { x } }",
        ),
        (
            "cpp",
            "[[leanker::ensures(result == x)]] uint8_t f(uint8_t x, bool flag) { if (flag) { return x; } else { return x; } }",
        ),
        (
            "rust",
            "/// @ensures: result == true_val\nfn f(true_val: bool) -> bool { let local: bool = true_val; local }",
        ),
        (
            "cpp",
            "// @ensures: result == true_val\nbool f(bool true_val) { const bool local = true_val; return local; }",
        ),
        (
            "rust",
            "/// @requires: x <= 254\n/// @ensures: result == x + 1\nfn f(x: u8) -> u8 { x + 1 }",
        ),
        (
            "cpp",
            "// @requires: x <= 254\n// @ensures: result == x + 1\nuint8_t f(uint8_t x) { return x + 1; }",
        ),
    ] {
        let receipt = verify(lang, source, "prove");
        assert!(
            receipt.contains("\"kernel_admitted\":true"),
            "{source}\n{receipt}"
        );
        assert!(
            receipt.contains("\"guard_elision_authorized\":false"),
            "{receipt}"
        );
        assert!(
            receipt.contains("\"correspondence_tier\":\"surface_source_unverified\""),
            "{receipt}"
        );
        assert!(
            receipt.contains("cannot authorize guard elision"),
            "{receipt}"
        );
        if source.contains("x + 1") {
            assert!(!receipt.contains("\"guards\":[]"), "{receipt}");
        }
    }
}

#[test]
fn native_ast_rejects_unsupported_and_ill_typed_programs() {
    for (lang, sig, bodies) in [
        (
            "rust",
            "fn f(x: u8) -> u8",
            vec![
                "let mut y = x; y",
                "x = x + 1; x",
                "while true { x }",
                "for y in x { x }",
                "&x",
                "x as u64",
                "if true { x }",
                "return x; x",
                "if true { x } else { x } x",
                "let x = 1; x",
                "let y: bool = x; x",
                "256",
                "x + true",
                "x - 1",
                "x / 1",
                "x % 1",
                "x(1)",
                "x[0]",
                "x.field",
                "let y = x; let y = x; y",
                "return x; return x;",
                "if true { let y = x; } else { x }",
                "1u8",
                "\"text\"",
                "x++",
                "x--",
                "x += 1; x",
            ],
        ),
        (
            "cpp",
            "uint8_t f(uint8_t x)",
            vec![
                "uint8_t y = x; return y;",
                "x = x + 1; return x;",
                "while (true) {} return x;",
                "for (;;) {} return x;",
                "return &x;",
                "return static_cast<uint8_t>(x);",
                "if (true) { return x; }",
                "return x; return x;",
                "if (true) { return x; } else {}",
                "return x + true;",
                "return 256;",
                "return x / 1;",
                "return x * false;",
            ],
        ),
    ] {
        for body in bodies {
            let source = format!("// @ensures: result == x\n{sig} {{ {body} }}");
            let receipt = verify(lang, &source, "prove");
            assert!(receipt.contains("\"ok\":false"), "{source}\n{receipt}");
        }
    }
    for (lang, source) in [
        (
            "rust",
            "// @ensures: result == x\nfn f(x: i64) -> i64 { x + 1 }",
        ),
        (
            "cpp",
            "// @ensures: result == x\nint f(int x) { return x + 1; }",
        ),
    ] {
        let receipt = verify(lang, source, "prove");
        assert!(
            receipt.contains("unsupported signed/overflowing arithmetic semantics"),
            "{receipt}"
        );
    }
    for prefix in [
        "// unknown\n",
        "/* comment */",
        "#[unknown(x)]",
        "#[lk::ensures(x)\n",
    ] {
        assert!(
            verify(
                "rust",
                &format!("{prefix} fn f(x: u8) -> u8 {{ x }}"),
                "prove"
            )
            .contains("\"ok\":false")
        );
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
