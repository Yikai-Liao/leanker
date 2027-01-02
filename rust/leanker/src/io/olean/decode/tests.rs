// SPDX-License-Identifier: BSD-2-Clause

use super::*;

// Append nodes to a genuine v2 region so the normal archive reader resolves
// every edge, including deliberately malformed back edges.
fn archive() -> (Vec<u8>, u64) {
    let bytes = std::fs::read(
        Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/support/olean/Proof.olean"),
    )
    .unwrap();
    let base = OleanArchive::open_single(&bytes)
        .unwrap()
        .header()
        .base_addr;
    (bytes, base)
}

fn ctor(bytes: &mut Vec<u8>, base: u64, tag: u8, fields: &[u64]) -> u64 {
    let ptr = base + bytes.len() as u64;
    let size = 8 + std::mem::size_of_val(fields);
    bytes.extend_from_slice(&[0, 0, 0, 0, size as u8, 0, fields.len() as u8, tag]);
    for field in fields {
        bytes.extend_from_slice(&field.to_le_bytes());
    }
    ptr
}

fn decode(bytes: &[u8], root: u64) -> Result<ExprId, KernelError> {
    let arch = OleanArchive::open_single(bytes).unwrap();
    ModBackend {
        label: "cycle-test",
        arch: &arch,
        env: &mut Environment::new(),
        caches: &mut ModuleDecodeCaches::default(),
    }
    .expr(root)
}

#[test]
fn rejects_cyclic_application() {
    let (mut bytes, base) = archive();
    let sort = ctor(&mut bytes, base, 3, &[1]);
    let app = base + bytes.len() as u64;
    ctor(&mut bytes, base, 5, &[sort, app]);
    let err = decode(&bytes, app).unwrap_err();
    assert!(err.message.contains("cyclic syntax graph"), "{err}");
}

#[test]
fn rejects_indirect_universe_cycle() {
    let (mut bytes, base) = archive();
    let succ = base + bytes.len() as u64;
    let max = succ + 16;
    ctor(&mut bytes, base, 1, &[max]);
    ctor(&mut bytes, base, 2, &[1, succ]);
    let sort = ctor(&mut bytes, base, 3, &[succ]);
    let err = decode(&bytes, sort).unwrap_err();
    assert!(err.message.contains("cyclic syntax graph"), "{err}");
}

#[test]
fn shared_nonleaf_nodes_are_not_cycles() {
    let (mut bytes, base) = archive();
    let succ = ctor(&mut bytes, base, 1, &[1]);
    let max = ctor(&mut bytes, base, 2, &[succ, succ]);
    let sort = ctor(&mut bytes, base, 3, &[max]);
    let app = ctor(&mut bytes, base, 5, &[sort, sort]);
    let root = ctor(&mut bytes, base, 5, &[app, app]);
    decode(&bytes, root).unwrap();
}
