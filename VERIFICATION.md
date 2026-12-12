# Verification Ledger — ARR-2026-15XPZCFB4T847870 (Version 2)

1. **Lean 4.36.0 Formalization (Zero Mathlib, `-DwarningAsError=true`):**
   - `lean/FiniteExposureMartingale.lean` — 14 audited headline theorems
   - `lean/GammaCouplingMatrix.lean` — 14 audited headline theorems
   - `lean/ExposureOrderAsymmetry.lean` — 11 audited headline theorems
   - `lean/MarkovPolymerChain.lean` — 13 audited headline theorems
   - `lean/ConditionalPolymerInfluence.lean` — 13 audited headline theorems
   - `lean/AuditAxioms.lean` — audits all **65** headline theorems (`[propext, Classical.choice, Quot.sound]` only; 0 `sorryAx`, 0 `ofReduceBool`, 0 `trustCompiler`).
2. **AST-Audited Zero-Float Exact Rational/SymPy Suite:**
   - `src/verify_zero_float.py` — 0 float literals, 0 float/complex casts, 0 floating-point imports; 5/5 exact suites PASSED.
   - `tests/test_doob_gamma_influence.py` — 7/7 tests PASSED under `pytest -v -W error`.
   - Exact numerical artifact: `data/verification_summary.json`.
3. **Scope Boundary:**
   - Unconditional theorems hold over arbitrary linearly ordered fields / finite probability spaces.
   - 4D polymer-remainder scale-uniform bounds and RG–Cauchy tails are strictly conditional on `(H-DEC-Γ) + (A1)-(A2) + (H-LIP)`; no unconditional 4D continuum Yang–Mills or Millennium mass-gap claim is made.
