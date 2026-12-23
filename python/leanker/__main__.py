# SPDX-License-Identifier: BSD-2-Clause
# pyright: strict
"""Command-line interface for Leanker."""

from __future__ import annotations

import argparse
import json
from collections.abc import Sequence
from pathlib import Path

from . import ClaimSet, __version__, check, polyglot_verify, verify


def _split_csv(items: Sequence[str] | None) -> list[str] | None:
    if items is None:
        return None
    return [part.strip() for raw in items for part in raw.split(",") if part.strip()]


def main(argv: Sequence[str] | None = None) -> int:
    """Run the Leanker command-line interface."""
    parser = argparse.ArgumentParser(prog="lk")
    parser.add_argument(
        "--version", "-V", action="version", version=f"lk {__version__}"
    )
    sub = parser.add_subparsers(dest="command", required=True)
    for command in ("check", "verify"):
        item = sub.add_parser(command)
        item.add_argument("sources", nargs="+")
        item.add_argument("--jobs", "-j", type=int)
        item.add_argument("--allow-axioms", action="append")
        item.add_argument("--require", action="append")
        item.add_argument("--olean-root", action="append")
        item.add_argument("--json", action="store_true")
    audit = sub.add_parser("audit")
    audit.add_argument("--against", required=True)
    audit.add_argument("candidates", nargs="+")
    audit.add_argument("--jobs", "-j", type=int)
    audit.add_argument("--allow-axioms", action="append")
    audit.add_argument("--require", action="append")
    audit.add_argument("--olean-root", action="append")
    audit.add_argument("--json", action="store_true")
    polyglot = sub.add_parser("polyglot")
    polyglot.add_argument("source")
    polyglot.add_argument("--language", required=True, choices=("python", "rust", "cpp"))
    polyglot.add_argument("--assurance-level", default="prove", choices=("prove", "instance", "concolic"))
    polyglot.add_argument("--json", action="store_true")
    args = parser.parse_args(argv)
    if args.command == "polyglot":
        try:
            receipt = polyglot_verify(
                Path(args.source).read_text(),
                language=args.language,
                assurance_level=args.assurance_level,
            )
            print(json.dumps(receipt))
            return 0 if receipt.get("kernel_admitted") else 1
        except Exception as error:
            print(json.dumps({"ok": False, "error": str(error)}))
            return 1
    axioms = _split_csv(args.allow_axioms)
    required = _split_csv(args.require)
    try:
        if args.command == "check":
            result = check(
                args.sources,
                jobs=args.jobs,
                allowed_axioms=axioms,
                require=required,
                olean_roots=args.olean_root,
            )
        elif args.command == "verify":
            result = verify(
                args.sources,
                jobs=args.jobs,
                allowed_axioms=axioms,
                require=required,
                olean_roots=args.olean_root,
            )
        else:
            candidate: str | Sequence[str] = (
                args.candidates[0] if len(args.candidates) == 1 else args.candidates
            )
            result = ClaimSet(args.against, candidate, required or ()).verify(
                jobs=args.jobs,
                allowed_axioms=axioms,
                olean_roots=args.olean_root,
            )
        print(json.dumps(result) if args.json else result)
        return 0 if result.get("ok", False) else 1
    except Exception as error:
        print(
            json.dumps({"ok": False, "error": str(error)}) if args.json else str(error)
        )
        return 1


if __name__ == "__main__":
    raise SystemExit(main())
