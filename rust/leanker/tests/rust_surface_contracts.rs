// SPDX-License-Identifier: BSD-2-Clause
//! The supported contract vocabulary through the public `leanker` facade.

use leanker as lk;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};

lk::specs!(inline);

mod nested {
    use crate::lk;

    #[lk::requires(x < 20)]
    #[lk::ensures(|res| *res == old(x) + 1)]
    pub(super) fn advance(x: u8) -> u8 {
        x + 1
    }
}

struct Cursor(u8);
#[derive(Debug, PartialEq, Eq)]
struct Full;
struct SlotLease<'a>(&'a mut Cursor);

impl Cursor {
    fn advance(&mut self) -> Result<(), Full> {
        if self.0 == 2 {
            return Err(Full);
        }
        self.0 += 1;
        Ok(())
    }

    #[lk::partial]
    #[lk::ensures(|result| lease_value(result) == lk::old(self.0) + u8::from(old(self.0) < 2))]
    fn lease(&mut self) -> Result<SlotLease<'_>, Full> {
        self.advance()?;
        Ok(SlotLease(self))
    }
}

fn lease_value(result: &Result<SlotLease<'_>, Full>) -> u8 {
    result.as_ref().map_or(2, |lease| lease.0.0)
}

fn twice(x: u32) -> u32 {
    x * 2
}

#[lk::refines(twice)]
fn double(x: u32) -> u32 {
    x + x
}

struct Text(String);

fn length(input: &Text) -> usize {
    input.0.len()
}

#[lk::refines(length)]
#[lk::ensures(|res| *res == old(text.0.len()))]
fn consume(text: Text) -> usize {
    text.0.into_bytes().len()
}

#[lk::requires(n != 0)]
#[lk::ensures(|res| *res == old(n) || *res == 0)]
fn generic<T, F: Fn() -> Vec<Vec<T>>>(f: F, n: usize) -> usize
where
    T: 'static,
{
    let _ = f();
    n
}

fn record(log: &std::cell::RefCell<Vec<u8>>, value: u8) -> bool {
    log.borrow_mut().push(value);
    true
}

#[lk::ensures(|res| *res == old(record(log, 3)) && record(log, 6))]
#[lk::requires(record(log, 1))]
#[lk::ensures(|res| *res == old(record(log, 4)) && record(log, 7))]
#[lk::requires(record(log, 2))]
fn phases(log: &std::cell::RefCell<Vec<u8>>) -> bool {
    record(log, 5)
}

#[lk::ensures(|r| *r == old(slice[0]))]
#[lk::requires(!slice.is_empty())]
fn head(slice: &[u32]) -> u32 {
    slice[0]
}

#[lk::ensures(|r| r.is_ok())]
fn fallible(use_question_mark: bool) -> Result<(), u16> {
    if use_question_mark {
        Err::<(), u8>(1)?;
    }
    Err(2)
}

fn panic_message<T>(f: impl FnOnce() -> T + std::panic::UnwindSafe) -> String {
    let err = match std::panic::catch_unwind(f) {
        Ok(_) => panic!("contract did not panic"),
        Err(err) => err,
    };
    err.downcast_ref::<&str>()
        .map(|s| (*s).to_owned())
        .or_else(|| err.downcast_ref::<String>().cloned())
        .unwrap()
}

#[test]
fn borrowed_result_and_early_exits() {
    let mut cursor = Cursor(1);
    let lease = cursor.lease().unwrap();
    assert_eq!(lease.0.0, 2);
    assert!(matches!(cursor.lease(), Err(Full)));
    for early in [false, true] {
        assert!(panic_message(|| fallible(early)).contains("lk::ensures failed"));
    }
}

#[test]
fn contracts_have_one_execution_and_order_checks_before_snapshots() {
    let log = std::cell::RefCell::new(Vec::new());
    assert!(phases(&log));
    assert_eq!(*log.borrow(), [1, 2, 3, 4, 5, 6, 7]);
    assert_eq!(head(&[5]), 5);
    assert!(panic_message(|| head(&[])).contains("lk::requires failed"));
}

#[test]
fn concrete_witnesses_and_owned_snapshots() {
    assert_eq!(nested::advance(5), 6);
    assert_eq!(double(7), 14);
    assert_eq!(consume(Text(String::from("rust"))), 4);
    assert_eq!(generic(|| vec![vec![1]], 2), 2);
    let proof: lk::Proof<lk::Le<u128>> = lk::have(lk::by_omega(1, 2));
    assert_eq!(
        lk::obtain(lk::calc(proof, lk::by_omega(2, 3))),
        lk::Le(1, 3)
    );
    assert!(
        panic_message(|| lk::calc(lk::by_omega(1, 2), lk::by_omega(3, 4))).contains("disconnected")
    );
}

#[allow(
    non_snake_case,
    reason = "regression test exercises uppercase template slot names"
)]
#[lk::requires(seed > 0)]
#[lk::ensures(|RET| *RET == old(seed) + 7)]
fn preserves_template_named_locals(seed: u32) -> u32 {
    let PRE = 1u32;
    let POST = 2u32;
    let SNAPSHOTS = 1u32;
    let OUT = 1u32;
    let ORIGINAL = 1u32;
    let RUN = 1u32;
    seed + PRE + POST + SNAPSHOTS + OUT + ORIGINAL + RUN
}

#[test]
fn decorated_function_preserves_template_named_locals() {
    assert_eq!(preserves_template_named_locals(10), 17);
}

struct CargoFixture(PathBuf);

impl CargoFixture {
    fn write(&self, name: &str, contents: &str) {
        let path = self.0.join(name);
        std::fs::create_dir_all(path.parent().unwrap()).unwrap();
        std::fs::write(path, contents).unwrap();
    }

    fn cargo(&self, args: &[&str]) -> Output {
        Command::new(env!("CARGO"))
            .args(args)
            .arg("--offline")
            .current_dir(&self.0)
            .env("CARGO_TARGET_DIR", self.0.join("target"))
            .output()
            .unwrap()
    }
}

impl Drop for CargoFixture {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

#[test]
fn detached_contract_activation_is_local_under_cargo_feature_unification() {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR"))
        .join(format!("surface-workspace-{}", std::process::id()));
    std::fs::create_dir(&dir).unwrap();
    let fixture = CargoFixture(dir);
    fixture.write(
        "Cargo.toml",
        "[workspace]\nresolver = \"3\"\nmembers = [\"lib_a\", \"app_b\"]\n",
    );
    let leanker = env!("CARGO_MANIFEST_DIR");
    fixture.write(
        "lib_a/Cargo.toml",
        &format!(
            r#"[package]
name = "lib_a"
version = "0.0.0"
edition = "2024"
[dependencies]
leanker = {{ path = {leanker:?}, default-features = false }}
"#
        ),
    );
    fixture.write(
        "app_b/Cargo.toml",
        &format!(
            r#"[package]
name = "app_b"
version = "0.0.0"
edition = "2024"
[features]
default = ["runtime-contracts"]
runtime-contracts = ["leanker/runtime-contracts"]
[dependencies]
leanker = {{ path = {leanker:?}, default-features = false }}
lib_a = {{ path = "../lib_a" }}
"#
        ),
    );
    for member in ["lib_a", "app_b"] {
        fixture.write(
            &format!("{member}/src/specs/mod.rs"),
            "// SPDX-License-Identifier: BSD-2-Clause\npub fn positive(n: i32) -> bool { n > 0 }\n",
        );
    }
    fixture.write(
        "lib_a/src/lib.rs",
        r#"// SPDX-License-Identifier: BSD-2-Clause
#![deny(warnings)]
use leanker as lk;
lk::specs!();

#[lk::requires(crate::specs::positive(n))]
pub fn value(n: i32) -> i32 { n }

#[test]
fn detached_checks_run_in_library_tests() {
    assert_eq!(value(1), 1);
    assert!(std::panic::catch_unwind(|| value(0)).is_err());
}
"#,
    );
    fixture.write(
        "app_b/src/main.rs",
        r#"// SPDX-License-Identifier: BSD-2-Clause
#![deny(warnings)]
use leanker as lk;
lk::specs!(runtime);

#[lk::requires(crate::specs::positive(n))]
fn value(n: i32) -> i32 { n }

fn main() {
    assert_eq!(lib_a::value(0), 0);
    assert_eq!(value(1), 1);
    println!("test-only dependency accepted inactive call");
    value(0);
}
"#,
    );
    let result = fixture.cargo(&["build", "-p", "app_b"]);
    assert!(
        result.status.success(),
        "{}",
        String::from_utf8_lossy(&result.stderr)
    );
    let result = fixture.cargo(&["run", "-p", "app_b"]);
    let stdout = String::from_utf8_lossy(&result.stdout);
    let stderr = String::from_utf8_lossy(&result.stderr);
    assert!(!result.status.success(), "runtime violation did not panic");
    assert!(
        stdout.contains("test-only dependency accepted inactive call"),
        "{stdout}\n{stderr}"
    );
    assert!(stderr.contains("lk::requires failed"), "{stderr}");
    let result = fixture.cargo(&["test", "-p", "lib_a"]);
    assert!(
        result.status.success(),
        "{}\n{}",
        String::from_utf8_lossy(&result.stdout),
        String::from_utf8_lossy(&result.stderr)
    );
}
