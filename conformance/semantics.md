# Shared semantics

This document defines the behavioral, error/panic, and memory guarantees shared across all language implementations of leanker.

1. Every public operation produces output equivalent to the reference oracle across empty, boundary, adversarial, and randomized canary inputs.
2. Invalid inputs fail deterministically without undefined behavior, leaks, or partial corruption of caller-owned state.
