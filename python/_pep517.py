# SPDX-License-Identifier: BSD-2-Clause
"""stdlib-only PEP 517 backend for the leanker C-ABI wheel."""
from __future__ import annotations

import base64
import csv
import hashlib
import io
import os
import platform
import subprocess
import sys
import tarfile
import zipfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
NAME = "leanker"
VERSION = "0.1.0"

def _metadata() -> bytes:
    return b"Metadata-Version: 2.1\nName: leanker\nVersion: 0.1.0\nRequires-Python: >=3.12\n\n"

def _tag() -> str:
    if sys.platform == "darwin": return "macosx_" + platform.mac_ver()[0].replace(".", "_") + "_" + platform.machine()
    if sys.platform == "win32": return "win_" + ("amd64" if sys.maxsize > 2**32 else "win32")
    machine = platform.machine()
    return ("manylinux_2_28_" + machine if platform.libc_ver()[0] == "glibc" else "linux_" + machine)

def build_wheel(wheel_directory: str, config_settings: object = None, metadata_directory: str | None = None) -> str:
    _ = (config_settings, metadata_directory)
    subprocess.run(["cargo", "build", "--release", "--locked", "-p", "leanker-ffi"], cwd=ROOT, check=True)
    ext = ".dylib" if sys.platform == "darwin" else ".dll" if sys.platform == "win32" else ".so"
    target = Path(os.environ.get("CARGO_TARGET_DIR", ROOT / "target"))
    lib = target / "release" / ("leanker_ffi" + ext if sys.platform == "win32" else "libleanker_ffi" + ext)
    dist = "leanker-0.1.0.dist-info"
    filename = f"leanker-0.1.0-py3-none-{_tag()}.whl"
    entries: dict[str, bytes] = {}
    for p in (ROOT / "python/leanker").rglob("*"):
        if p.is_file(): entries[p.relative_to(ROOT / "python").as_posix()] = p.read_bytes()
    entries["leanker/" + lib.name] = lib.read_bytes()
    entries[dist + "/METADATA"] = _metadata()
    entries[dist + "/WHEEL"] = f"Wheel-Version: 1.0\nGenerator: leanker\nRoot-Is-Purelib: false\nTag: py3-none-{_tag()}\n".encode()
    record = io.StringIO()
    writer = csv.writer(record, lineterminator="\n")
    for key, value in entries.items():
        digest = base64.urlsafe_b64encode(hashlib.sha256(value).digest()).rstrip(b"=").decode()
        writer.writerow((key, "sha256=" + digest, len(value)))
    writer.writerow((dist + "/RECORD", "", ""))
    entries[dist + "/RECORD"] = record.getvalue().encode()
    out = Path(wheel_directory); out.mkdir(parents=True, exist_ok=True)
    with zipfile.ZipFile(out / filename, "w", zipfile.ZIP_DEFLATED) as z:
        for key, value in entries.items(): z.writestr(key, value)
    return filename

def build_sdist(sdist_directory: str, config_settings: object = None) -> str:
    _ = config_settings
    name = "leanker-0.1.0.tar.gz"; out = Path(sdist_directory); out.mkdir(parents=True, exist_ok=True)
    with tarfile.open(out / name, "w:gz") as archive:
        for p in [ROOT / "pyproject.toml", ROOT / "Cargo.toml", ROOT / "Cargo.lock", * (ROOT / "python").rglob("*")]:
            if p.is_file(): archive.add(p, arcname="leanker-0.1.0/" + p.relative_to(ROOT).as_posix())
    return name

def build_editable(wheel_directory: str, config_settings: object = None, metadata_directory: str | None = None) -> str:
    return build_wheel(wheel_directory, config_settings, metadata_directory)

def prepare_metadata_for_build_wheel(metadata_directory: str, config_settings: object = None) -> str:
    _ = config_settings
    path = Path(metadata_directory) / "leanker-0.1.0.dist-info"; path.mkdir(parents=True, exist_ok=True)
    (path / "METADATA").write_bytes(_metadata())
    (path / "WHEEL").write_text(f"Wheel-Version: 1.0\nGenerator: leanker\nRoot-Is-Purelib: false\nTag: py3-none-{_tag()}\n")
    return path.name

prepare_metadata_for_build_editable = prepare_metadata_for_build_wheel
