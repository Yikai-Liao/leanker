#!/usr/bin/env bash
# SPDX-License-Identifier: BSD-2-Clause
set -euo pipefail
GRH_DIR="${GRH_DIR:-/private/tmp/grh-bench}"
BIN="${LEANKER_BIN:-$(cd "$(dirname "$0")/.." && pwd)/target/release/leanker}"
JOBS="${JOBS:-10}"
mkdir -p "$GRH_DIR"
if [ ! -f "$GRH_DIR/challenge.ndjson" ]; then
  curl -sSfL https://math.mit.edu/~drew/shortgrh/challenge.ndjson.zst | zstd -d -o "$GRH_DIR/challenge.ndjson"
fi
if [ ! -f "$GRH_DIR/compact-solution.ndjson" ]; then
  curl -sSfL https://math.mit.edu/~drew/shortgrh/compact-solution.ndjson.zst | zstd -d -o "$GRH_DIR/compact-solution.ndjson"
fi
/usr/bin/time -l "$BIN" -j "$JOBS" "$GRH_DIR/challenge.ndjson"
/usr/bin/time -l "$BIN" -j "$JOBS" \
  --allow-axioms propext,Classical.choice,Quot.sound \
  --require riemannHypothesis,riemannZeta_eq_zero_re,LFunction_ne_zero_of_half_lt_re,LFunction_eq_zero_re,LFunction_eq_zero_re_of_isPrimitive \
  "$GRH_DIR/compact-solution.ndjson"
