# Non-Product Doob Exposure-Filtration Influence, Marton–Samson Coupling Matrices, Sharp Exposure-Order Asymmetry, and Conditional Polymer-Remainder Bounds

**Canonical Record:** `ARR-2026-15XPZCFB4T847870` (Version 2) · [airr.science/papers/ARR-2026-15XPZCFB4T847870/](https://airr.science/papers/ARR-2026-15XPZCFB4T847870/)  
**Author:** Lluis Eriksson, Independent Researcher, Östersund, Sweden (`editor@airr.science`)  
**Licenses:** Code & Data `MIT`, Manuscript `CC-BY-4.0`, Metadata `CC0-1.0`

## Overview

This repository contains the complete, self-contained Version 2 reconstruction of `ARR-2026-15XPZCFB4T847870`, including:
- **65 audited Lean 4.36.0 theorems** (zero Mathlib, `-DwarningAsError=true`, `0 sorry`, `0 admit`, `0 native_decide`, axioms strictly within `[propext, Classical.choice, Quot.sound]`) across 5 modular libraries (`lean/FiniteExposureMartingale.lean`, `lean/GammaCouplingMatrix.lean`, `lean/ExposureOrderAsymmetry.lean`, `lean/MarkovPolymerChain.lean`, `lean/ConditionalPolymerInfluence.lean`) plus `lean/AuditAxioms.lean`.
- **AST-audited zero-float exact rational & SymPy verification suite** (`src/verify_zero_float.py`, 5/5 suites) and `pytest -v -W error` test suite (`tests/test_doob_gamma_influence.py`, 7/7 tests).
- **Publication-grade manuscript** (`paper.tex`, `references.bib`, `figures/*.pdf`, `paper.pdf`).

## Reproduce Verification Locally

```bash
# 1. Lean 4.36.0 formal build & 65-theorem axiom audit
lake build
lake env lean lean/AuditAxioms.lean

# 2. AST zero-float guard, exact rational/SymPy suite, and pytest -W error
python3 src/verify_zero_float.py
pytest -v -W error tests/
```
