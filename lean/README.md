# A renorming of c₀ with the fixed point property

Lean 4 and Mathlib, v4.37.0-rc2. This archive contains the original Lean
sources and the separate proof of Proposition 3.1 for the arXiv-2 manuscript.
The Lean toolchain and Mathlib dependency are pinned in lean-toolchain and
lake-manifest.json. Dependency sources and compiled caches are not included.

## Verification

From the extracted project root, with Elan and Git installed, fetch the
Mathlib cache if needed and run the checks below. The initial installation
and cache download require internet access.

```sh
lake exe cache get
lake build FPPc0.Audit
lake env lean FPPc0/Audit.lean
lake build FPPc0.SequentialNormalStructure
lake env lean FPPc0/SequentialNormalStructure.lean
```

## Statements

* `FPPc0.main_theorem` in `FPPc0/MainTheorem.lean` gives Theorem 1.1.
  `FPPc0/Audit.lean` also restates the theorem with its predicates unfolded.
* `FPPc0.proposition_3_1` in `FPPc0/SequentialNormalStructure.lean`
  proves normal structure on the real spaces ℓ∞ and c₀ equipped with
  the specified norms, for every positive distortion parameter.
  The last lines print the diameter, the definition of normal structure,
  the statement and its axiom dependencies.

The original proof of the fixed point theorem still uses the earlier
compact-case result in `FPPc0/NormalStructure.lean`. The new module uses
the original finite constraint lemma and the same norms. Its sequential
argument does not invoke that compact-case normal structure theorem.
No coordinatewise compactness or closedness is required in Proposition 3.1.

The expected axiom list for each of the two results is
`[propext, Classical.choice, Quot.sound]`.
