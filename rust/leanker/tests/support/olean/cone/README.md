# Transitive import-all fixture

These are original synthetic fixtures, not files produced by Lean or taken
from a Lean distribution. They encode the relevant Lean 4.35-style v2
compacted-region records consumed by the pinned flexser reader. The version
field describes that layout; the all-zero revision is a placeholder.

- `ConeRoot.olean` imports `ConeMiddle` normally and declares nothing.
- `ConeMiddle.olean` imports all of `ConeProvider` and exports `PublicId`.
  The body is a constant reference to `HiddenId`, not a standalone proof.
- The public and server parts of `ConeProvider` declare nothing. The private
  part declares `HiddenId`, `ExtraId`, the numeric-only `Numeric.42`, and
  two distinct theorems that display as `Numeric.43` (`Name.num` and
  `Name.str`). Each has type `(P : Prop) → P → P` and proof `fun P p => p`.
  Nothing depends on `ExtraId` or either sibling, so each must be seeded
  explicitly to enter the cone. The private part references the proof and
  type in the server region and an empty array in the public region, so
  this is a chained three-part archive.

Regenerate the committed files with
`python3 rust/leanker/tests/support/olean/cone/generate.py` from the repository
root. The tests use the committed bytes and do not run Python or Lean.
