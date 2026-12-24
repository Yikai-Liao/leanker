# SPDX-License-Identifier: BSD-2-Clause
"""stdlib-only PEP 517 backend for the Leanker SDK."""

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
import tomllib
import zipfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


def _project() -> dict[str, object]:
    """Load canonical project metadata."""
    return tomllib.loads((ROOT / "pyproject.toml").read_text())["project"]


def _metadata() -> bytes:
    """Render core wheel metadata and the project readme."""
    project = _project()
    lines = [
        "Metadata-Version: 2.1",
        f"Name: {project['name']}",
        f"Version: {project['version']}",
        f"Summary: {project['description']}",
        f"Requires-Python: {project['requires-python']}",
        "License: BSD-2-Clause",
    ]
    authors = project["authors"]
    if not isinstance(authors, list):
        raise TypeError("project.authors must be a list")
    for author in authors:
        if not isinstance(author, dict):
            raise TypeError("each project.authors entry must be a dictionary")
        lines.append(f"Author-email: {author['name']} <{author['email']}>")
    classifiers = project["classifiers"]
    if not isinstance(classifiers, list):
        raise TypeError("project.classifiers must be a list")
    for classifier in classifiers:
        lines.append(f"Classifier: {classifier}")
    urls = project["urls"]
    if not isinstance(urls, dict):
        raise TypeError("project.urls must be a dictionary")
    for key, value in urls.items():
        lines.append(f"Project-URL: {key}, {value}")
    return (
        "\n".join(lines[:])
        + "\nDescription-Content-Type: text/markdown\n\n"
        + (ROOT / "README.md").read_text()
    ).encode()


def _macos_target() -> str:
    """Return the macOS deployment target used for native builds and tags."""
    return os.environ.get("MACOSX_DEPLOYMENT_TARGET") or "11.0"


def _tag() -> str:
    """Return the current platform's wheel platform tag."""
    machine = platform.machine()
    if sys.platform == "darwin":
        parts = _macos_target().split(".")
        major = int(parts[0])
        minor = 0 if major >= 11 else int(parts[1] if len(parts) > 1 else 0)
        arch = "arm64" if machine.lower() in ("arm64", "aarch64") else "x86_64"
        return f"macosx_{major}_{minor}_{arch}"
    if sys.platform == "win32":
        arch = machine.lower()
        return (
            "win_arm64"
            if arch in ("arm64", "aarch64")
            else "win_amd64"
            if sys.maxsize > 2**32
            else "win32"
        )
    libc, version = platform.libc_ver()
    if libc == "glibc" and version:
        major, minor = version.split(".")[:2]
        return f"manylinux_{major}_{minor}_{machine}"
    return f"linux_{machine}"


def _metadata_files(entries: dict[str, bytes], dist: str) -> None:
    entries[dist + "/METADATA"] = _metadata()
    entries[dist + "/LICENSE"] = (ROOT / "LICENSE").read_bytes()
    entries[dist + "/entry_points.txt"] = (
        b"[console_scripts]\nlk = leanker.__main__:main\n"
    )


def build_wheel(
    wheel_directory: str,
    config_settings: object = None,
    metadata_directory: str | None = None,
) -> str:
    """Build a platform wheel with the native engine."""
    _ = (config_settings, metadata_directory)
    project = _project()
    name, version = str(project["name"]), str(project["version"])
    env = os.environ.copy()
    if sys.platform == "darwin":
        env.setdefault("MACOSX_DEPLOYMENT_TARGET", _macos_target())
    subprocess.run(
        ["cargo", "build", "--release", "--locked", "-p", "leanker-ffi"],
        cwd=ROOT,
        env=env,
        check=True,
    )
    ext = (
        ".dylib"
        if sys.platform == "darwin"
        else ".dll"
        if sys.platform == "win32"
        else ".so"
    )
    libname = "leanker_ffi" + ext if sys.platform == "win32" else "libleanker_ffi" + ext
    target = Path(os.environ.get("CARGO_TARGET_DIR", ROOT / "target"))
    lib = target / "release" / libname
    dist = f"{name}-{version}.dist-info"
    filename = f"{name}-{version}-py3-none-{_tag()}.whl"
    entries: dict[str, bytes] = {}
    excluded = {"__pycache__", ".DS_Store"}
    for path in (ROOT / "python/leanker").rglob("*"):
        if (
            path.is_file()
            and not any(part in excluded for part in path.parts)
            and path.suffix not in {".pyc", ".pyo", ".so", ".dylib", ".dll"}
        ):
            entries[path.relative_to(ROOT / "python").as_posix()] = path.read_bytes()
    entries["leanker/" + lib.name] = lib.read_bytes()
    _metadata_files(entries, dist)
    tag = _tag()
    entries[dist + "/WHEEL"] = (
        f"Wheel-Version: 1.0\nGenerator: leanker\nRoot-Is-Purelib: false\nTag: py3-none-{tag}\n".encode()
    )
    record = io.StringIO()
    writer = csv.writer(record, lineterminator="\n")
    for key, value in entries.items():
        digest = (
            base64.urlsafe_b64encode(hashlib.sha256(value).digest())
            .rstrip(b"=")
            .decode()
        )
        writer.writerow((key, "sha256=" + digest, len(value)))
    writer.writerow((dist + "/RECORD", "", ""))
    entries[dist + "/RECORD"] = record.getvalue().encode()
    output = Path(wheel_directory)
    output.mkdir(parents=True, exist_ok=True)
    with zipfile.ZipFile(output / filename, "w", zipfile.ZIP_DEFLATED) as archive:
        for key, value in entries.items():
            archive.writestr(key, value)
    return filename


def build_sdist(sdist_directory: str, config_settings: object = None) -> str:
    """Build a source archive containing the complete Rust workspace."""
    _ = config_settings
    project = _project()
    name, version = str(project["name"]), str(project["version"])
    filename = f"{name}-{version}.tar.gz"
    output = Path(sdist_directory)
    output.mkdir(parents=True, exist_ok=True)
    paths = [
        ROOT / item
        for item in (
            "pyproject.toml",
            "Cargo.toml",
            "Cargo.lock",
            "LICENSE",
            "README.md",
        )
    ]
    for subdir in (
        "python",
        "proofs",
        "rust/leanker",
        "rust/leanker-ffi",
        "bench/rust",
    ):
        paths.extend((ROOT / subdir).rglob("*"))
    seen: set[str] = set()
    with tarfile.open(output / filename, "w:gz") as archive:
        for path in paths:
            if not path.is_file():
                continue
            rel = path.relative_to(ROOT)
            rel_posix = rel.as_posix()
            if (
                rel_posix not in seen
                and not any(part in {"__pycache__", "target"} for part in rel.parts)
                and path.name != ".DS_Store"
                and path.suffix not in {".pyc", ".pyo", ".so", ".dylib", ".dll"}
            ):
                seen.add(rel_posix)
                archive.add(path, arcname=f"{name}-{version}/{rel_posix}")
    return filename


def build_editable(
    wheel_directory: str,
    config_settings: object = None,
    metadata_directory: str | None = None,
) -> str:
    """Build an editable-compatible wheel."""
    return build_wheel(wheel_directory, config_settings, metadata_directory)


def prepare_metadata_for_build_wheel(
    metadata_directory: str, config_settings: object = None
) -> str:
    """Write wheel metadata to the requested directory."""
    _ = config_settings
    project = _project()
    name, version = str(project["name"]), str(project["version"])
    path = Path(metadata_directory) / f"{name}-{version}.dist-info"
    path.mkdir(parents=True, exist_ok=True)
    (path / "METADATA").write_bytes(_metadata())
    (path / "WHEEL").write_text(
        f"Wheel-Version: 1.0\nGenerator: leanker\nRoot-Is-Purelib: false\nTag: py3-none-{_tag()}\n"
    )
    return path.name


prepare_metadata_for_build_editable = prepare_metadata_for_build_wheel
