# Non-Product Doob Exposure-Filtration Influence, Marton–Samson Coupling Matrices, Sharp Exposure-Order Asymmetry, and Conditional Polymer-Remainder Bounds

**Record:** `ARR-2026-15XPZCFB4T847870` (Version 2)  
**Author:** Lluis Eriksson, Independent Researcher, Östersund, Sweden (`editor@airr.science`)  
**Date:** 2026-12-12  
**Repository:** https://github.com/lluiseriksson/doob-gamma-coupling-influence-v2 (tag `v1.0.0`)

## Summary

Complete self-contained Version 2 reconstruction of `ARR-2026-15XPZCFB4T847870`. Retracts Version 1's false measure-independent raw-oscillation Doob increment bound (v1 Lemma 3.4 / Proposition 3.5), its claim that no mixing hypothesis is needed (v1 Remark 3.3), and any unconditional 4D continuum Yang–Mills or RG–Cauchy claims, and further exposes via a 3-spin parity-switch counterexample that v1 Remark 3.6's coordinate-wise marginal TV matrix is also insufficient for non-additive observables.

Formalizes 65 audited headline theorems in standalone zero-Mathlib Lean 4.36.0 (`-DwarningAsError=true`, `0 sorry`, standard axioms only), paired with an AST-audited zero-float SymPy/pytest suite (`5/5` suites, `7/7` `pytest -W error`):
1. Exact finite exposure filtrations, conditional $L^2$-projection orthogonality, measure-independent Doob covariance identity, conditional Bhatia–Davis variance refinement, and corrected conditional-oscillation Doob bound.
2. Constructive maximal couplings, Hamming telescoping, Marton–Samson–Paulín joint-suffix coupling matrix ($\Gamma$-matrix) influence bounds, square-root-free algebraic Schur test, and $\Gamma$-amplified Azuma–Hoeffding MGF and Chernoff tail bounds.
3. Sharp $\Theta(n)$ exposure-order asymmetry on pure-binary large-field indicator models ($\{0,1\}^{m+1}$, ratio $> m/4$) and block-spin macro-to-micro models (exact ratio $m$), plus exact $K_{1,m}$ broadcast-star $\Gamma$-amplification.
4. Correlated Markov polymer chain exact Toeplitz $\Gamma^{(n)}_{ij}(\rho) = \rho^{j-i}$, volume-uniform Schur ceiling $(1-\rho)^{-1}$, exact closed-form magnetization variance refuting v1 at every $\rho > 0$, and exact step-0 sharpness on exponentially weighted observables.
5. Conditional 4D scale-uniform polymer-remainder Doob bound under `(H-DEC-Γ)`, general $(d,\Delta)$ scaling dichotomy, geometric exposure-tree discharge, conditional Duhamel RG–Cauchy tail, and a $16^k$ UV divergence obstruction when `(H-DEC-Γ)` fails.
