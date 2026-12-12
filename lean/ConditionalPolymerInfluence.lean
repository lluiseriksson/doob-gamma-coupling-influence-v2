import MarkovPolymerChain

/-!
# Module 5: Exact Refutations of v1 Claims & Conditional Polymer-Remainder Influence Bounds

Standalone zero-Mathlib Lean 4.36.0 formalization of:
1. **Exact Refutations of Version 1 Claims:**
   - Exact 2-spin perfectly correlated refutation of v1 Lemma 3.4 / Proposition 3.5
     (`osc_1(F) = 0`, yet `E[(Δ_0 F)²] = 1 > 0`).
   - **Original 3-spin Parity-Switch Refutation of v1 Remark 3.6 (Marginal TV vs Joint-Suffix Coupling):**
     on the 4-state parity-switch distribution over `(X_1, X_2, X_3) ∈ {0, 1}³` with
     `F = 1{X_2 = X_3}`, coordinate-wise marginal TV vanishes identically
     (`d_TV(L(X_2|X_1=0), L(X_2|X_1=1)) = 0` and `d_TV(L(X_3|X_1=0), L(X_3|X_1=1)) = 0`),
     so `Γ^{marg} = I_3` gives `(Γ^{marg} · osc(F))_0 = 0`, yet `osc̃_0(F) = 1` and
     `E[(Δ_0 F)²] = 1/4 > 0`!
   - **Joint-Suffix Coupling Rescue Theorem:** EVERY valid joint coupling `π` of
     `L(X_2, X_3 | X_1 = 0)` and `L(X_2, X_3 | X_1 = 1)` satisfies
     `P_π(Y_2 ≠ Z_2) + P_π(Y_3 ≠ Z_3) ≥ 1 = osc̃_0(F)`, proving why the Marton–Samson–Paulín
     joint-suffix matrix succeeds precisely where coordinate-wise marginal TV fails.
   - Unbounded volume-factor refutation of any universal measure-independent constant `C`.
2. **Conditional Polymer-Remainder Doob Influence Theory (`(H-DEC-Γ)`):**
   - Exact lattice-animal geometric polymer localization ceiling under `(A1)–(A2)` + Lemma 1.1.
   - Exact 4D scale cancellation `4 (L/a_0)^4 2^{4k} (2^{-2k})² = 4 (L/a_0)^4` and general
     `(d, Δ)` scaling dichotomy (`2 Δ ≥ d` necessary and sufficient for scale-uniformity).
   - Geometric exposure-tree coupling discharge (`b ρ < 1 ⟹ R(Γ), C(Γ) ≤ C_0 / (1 - b ρ)`).
   - Main Conditional Theorem (`conditional_polymer_doob_bound`): uniform bound on
     `σ_{ν_{k,t}}(V_k^{irr})²` under `(A1)–(A2) + Lemma 1.1 + (H-DEC-Γ)`.
   - Conditional Duhamel covariance one-step rate `O(4^{-k})` and finite RG–Cauchy tail
     under `(H-DEC-Γ) + (A1)–(A2) + (H-LIP)`, plus a quantitative necessity obstruction
     showing UV divergence `Θ(16^k)` if `(H-DEC-Γ)` fails at strong persistence.
-/

namespace DoobGammaInfluence

set_option linter.unusedSectionVars false

section RefutationsOfV1

variable {K : Type} [Lean.Grind.Field K] [LE K] [LT K]
  [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [Lean.Grind.OrderedRing K]

/-- Two-state uniform probability measure for perfectly correlated spins `X_1 = X_2 ∈ {-1, +1}`. -/
def unif2 (K : Type) [Lean.Grind.Field K] [LE K] [LT K]
    [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [Lean.Grind.OrderedRing K] : FinProb 2 K where
  w := fun _ => (1 : K) / 2
  w_nonneg := fun _ => div_nonneg_of
    (by have := Lean.Grind.OrderedRing.zero_lt_one (R := K); grind)
    (by have := two_pos (K := K); grind)
  w_sum_one := by
    rw [fsum2]
    rw [Lean.Grind.Field.div_eq_mul_inv]
    have h2inv : (2 : K) * 2⁻¹ = 1 := Lean.Grind.Field.mul_inv_cancel two_ne_zero
    grind

/-- Two-step filtration on the perfectly correlated 2-spin space (`F_0 = trivial`, `F_1 = σ(X_1)`, `F_2 = σ(X_1, X_2)`). -/
def filtTwoSpin : ExposureFiltration 2 2 where
  cell := fun t ω => if t.val = 0 then 0 else ω.val
  trivial_zero := fun _ _ => rfl
  discrete_last := fun ω₁ ω₂ h => Fin.ext h
  refines := fun t ω₁ ω₂ h => by
    match t with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => exact h

/-- Theorem 52: Exact 2-spin refutation of v1 Lemma 3.4 / Proposition 3.5:
    for `X_1 = X_2 ∈ {-1, +1}` symmetric and `F(x_1, x_2) = x_2` (`osc_1(F) = 0`),
    the step-0 Doob increment satisfies `E[(Δ_0 F)²] = 1 > 0 = (1/4) · 0²`. -/
theorem v1_two_spin_refutation :
    expVal (unif2 K) (fun ω =>
      doobInc (unif2 K) filtTwoSpin (spin (K := K)) ⟨0, by omega⟩ ω *
      doobInc (unif2 K) filtTwoSpin (spin (K := K)) ⟨0, by omega⟩ ω) = 1 ∧
    (0 : K) < expVal (unif2 K) (fun ω =>
      doobInc (unif2 K) filtTwoSpin (spin (K := K)) ⟨0, by omega⟩ ω *
      doobInc (unif2 K) filtTwoSpin (spin (K := K)) ⟨0, by omega⟩ ω) := by
  have h2inv : (2 : K) * 2⁻¹ = 1 := Lean.Grind.Field.mul_inv_cancel two_ne_zero
  have h01 := Lean.Grind.OrderedRing.zero_lt_one (R := K)
  have hmean : expVal (unif2 K) (spin (K := K)) = 0 := by
    unfold expVal; rw [fsum2]; dsimp [unif2, spin]; grind
  have hM1 : ∀ ω : Fin 2,
      doobMart (unif2 K) filtTwoSpin (spin (K := K)) ⟨1, by omega⟩ ω = spin ω := by
    intro ω
    have hw : (0 : K) < (unif2 K).w ω := by
      change (0 : K) < (1 : K) / 2
      rw [Lean.Grind.Field.div_eq_mul_inv]
      exact mul_pos_of h01 (inv_pos_of two_pos)
    have heq : doobMart (unif2 K) filtTwoSpin (spin (K := K)) ⟨1, by omega⟩ ω =
        doobMart (unif2 K) filtTwoSpin (spin (K := K)) (Fin.last 2) ω := rfl
    rw [heq, doobMart_last (unif2 K) filtTwoSpin (spin (K := K)) hw]
  have hInc : ∀ ω : Fin 2,
      doobInc (unif2 K) filtTwoSpin (spin (K := K)) ⟨0, by omega⟩ ω = spin ω := by
    intro ω
    unfold doobInc
    have hs : (⟨0, by omega⟩ : Fin 2).succ = ⟨1, by omega⟩ := Fin.ext rfl
    have hc : (⟨0, by omega⟩ : Fin 2).castSucc = ⟨0, by omega⟩ := Fin.ext rfl
    rw [hs, hc, hM1 ω, doobMart_zero (unif2 K) filtTwoSpin (spin (K := K)) ω, hmean]; grind
  have hE : expVal (unif2 K) (fun ω =>
      doobInc (unif2 K) filtTwoSpin (spin (K := K)) ⟨0, by omega⟩ ω *
      doobInc (unif2 K) filtTwoSpin (spin (K := K)) ⟨0, by omega⟩ ω) = 1 := by
    have hcongr : (fun ω =>
        doobInc (unif2 K) filtTwoSpin (spin (K := K)) ⟨0, by omega⟩ ω *
        doobInc (unif2 K) filtTwoSpin (spin (K := K)) ⟨0, by omega⟩ ω) = (fun _ => (1 : K)) := by
      funext ω; rw [hInc ω, spin_sq ω]
    rw [hcongr, expVal_const]
  exact ⟨hE, by rw [hE]; exact h01⟩

/-- Coordinates of the 4-state parity-switch model on `{0, 1}³`:
    `0 ↦ (0, 0, 0)`, `1 ↦ (0, 1, 1)`, `2 ↦ (1, 0, 1)`, `3 ↦ (1, 1, 0)`. -/
def parityCoord (ω : Fin 4) (j : Fin 3) : Nat :=
  match ω.val, j.val with
  | 0, 0 => 0 | 0, 1 => 0 | 0, _ => 0
  | 1, 0 => 0 | 1, 1 => 1 | 1, _ => 1
  | 2, 0 => 1 | 2, 1 => 0 | 2, _ => 1
  | _, 0 => 1 | _, 1 => 1 | _, _ => 0

/-- Non-additive parity observable `F(x_1, x_2, x_3) = 1{x_2 = x_3}` on the 4-state parity-switch model:
    equals `1` on `{0, 1}` (`X_1 = 0`) and `0` on `{2, 3}` (`X_1 = 1`), with `osc_1(F) = 0`. -/
def parityObs : Fin 4 → K
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => 0
  | ⟨3, _⟩ => 0

/-- Filtration exposing `X_1`, then `X_2`, then `X_3` on the 4-state parity-switch model. -/
def filtParity4 : ExposureFiltration 4 3 where
  cell := fun t ω =>
    match t.val with
    | 0 => 0
    | 1 => parityCoord ω ⟨0, by omega⟩
    | _ => ω.val
  trivial_zero := fun _ _ => rfl
  discrete_last := fun ω₁ ω₂ h => Fin.ext h
  refines := fun t ω₁ ω₂ h => by
    match t with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ =>
      have heq : ω₁ = ω₂ := Fin.ext h
      rw [heq]
    | ⟨2, _⟩ => exact h

/-- Conditional law of `(X_2, X_3)` given `X_1 = 0` (`Unif({0, 1})` on `Fin 4`). -/
def parityCondZero (K : Type) [Lean.Grind.Field K] [LE K] [LT K]
    [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [Lean.Grind.OrderedRing K] : FinProb 4 K where
  w := fun ω => if ω.val < 2 then (1 : K) / 2 else 0
  w_nonneg := fun ω => by
    split
    · exact div_nonneg_of (by have := Lean.Grind.OrderedRing.zero_lt_one (R := K); grind)
        (by have := two_pos (K := K); grind)
    · grind
  w_sum_one := by
    rw [fsum4]; dsimp
    rw [Lean.Grind.Field.div_eq_mul_inv]
    have h2inv : (2 : K) * 2⁻¹ = 1 := Lean.Grind.Field.mul_inv_cancel two_ne_zero
    grind

/-- Conditional law of `(X_2, X_3)` given `X_1 = 1` (`Unif({2, 3})` on `Fin 4`). -/
def parityCondOne (K : Type) [Lean.Grind.Field K] [LE K] [LT K]
    [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [Lean.Grind.OrderedRing K] : FinProb 4 K where
  w := fun ω => if ω.val < 2 then 0 else (1 : K) / 2
  w_nonneg := fun ω => by
    split
    · grind
    · exact div_nonneg_of (by have := Lean.Grind.OrderedRing.zero_lt_one (R := K); grind)
        (by have := two_pos (K := K); grind)
  w_sum_one := by
    rw [fsum4]; dsimp
    rw [Lean.Grind.Field.div_eq_mul_inv]
    have h2inv : (2 : K) * 2⁻¹ = 1 := Lean.Grind.Field.mul_inv_cancel two_ne_zero
    grind

/-- Marginal conditional law of coordinate `j ∈ {1, 2}` (`X_2` or `X_3`) under `p : FinProb 4 K`. -/
def coordMarginal (p : FinProb 4 K) (j : Fin 3) : FinProb 2 K where
  w := fun b => fsum (fun ω : Fin 4 => if parityCoord ω j = b.val then p.w ω else 0)
  w_nonneg := fun b => fsum_nonneg (fun ω => by split; exact p.w_nonneg ω; grind)
  w_sum_one := by
    rw [fsum2, ← fsum_add]
    rw [← p.w_sum_one]
    apply fsum_congr; intro ω
    have hbin : parityCoord ω j = 0 ∨ parityCoord ω j = 1 := by
      match ω, j with
      | ⟨0, _⟩, ⟨0, _⟩ => exact Or.inl rfl | ⟨0, _⟩, ⟨1, _⟩ => exact Or.inl rfl | ⟨0, _⟩, ⟨2, _⟩ => exact Or.inl rfl
      | ⟨1, _⟩, ⟨0, _⟩ => exact Or.inl rfl | ⟨1, _⟩, ⟨1, _⟩ => exact Or.inr rfl | ⟨1, _⟩, ⟨2, _⟩ => exact Or.inr rfl
      | ⟨2, _⟩, ⟨0, _⟩ => exact Or.inr rfl | ⟨2, _⟩, ⟨1, _⟩ => exact Or.inl rfl | ⟨2, _⟩, ⟨2, _⟩ => exact Or.inr rfl
      | ⟨3, _⟩, ⟨0, _⟩ => exact Or.inr rfl | ⟨3, _⟩, ⟨1, _⟩ => exact Or.inr rfl | ⟨3, _⟩, ⟨2, _⟩ => exact Or.inl rfl
    rcases hbin with h0 | h1
    · rw [my_if_pos h0, my_if_neg (by rw [h0]; simp)]; grind
    · rw [my_if_neg (by rw [h1]; simp), my_if_pos h1]; grind

/-- Theorem 53: Original 3-Spin Parity-Switch Refutation of v1 Remark 3.6 (Marginal TV Insufficient):
    on the 4-state parity-switch model with non-additive observable `F = 1{X_2 = X_3}` (`osc_1(F) = 0`),
    BOTH coordinate-wise marginal total variations vanish identically:
      `d_TV(L(X_2 | X_1 = 0), L(X_2 | X_1 = 1)) = 0` and
      `d_TV(L(X_3 | X_1 = 0), L(X_3 | X_1 = 1)) = 0`,
    yet `|M_1(X_1 = 0) - M_1(X_1 = 1)| = 1 > 0` and `E[(Δ_0 F)²] = 1/4 > 0`! -/
theorem v1_remark36_marginal_tv_refutation :
    tvDist (coordMarginal (parityCondZero K) ⟨1, by omega⟩)
           (coordMarginal (parityCondOne K) ⟨1, by omega⟩) = 0 ∧
    tvDist (coordMarginal (parityCondZero K) ⟨2, by omega⟩)
           (coordMarginal (parityCondOne K) ⟨2, by omega⟩) = 0 ∧
    kabs (doobMart (unif4 K) filtParity4 (parityObs (K := K)) ⟨1, by omega⟩ ⟨0, by omega⟩ -
          doobMart (unif4 K) filtParity4 (parityObs (K := K)) ⟨1, by omega⟩ ⟨2, by omega⟩) = 1 ∧
    expVal (unif4 K) (fun ω =>
      doobInc (unif4 K) filtParity4 (parityObs (K := K)) ⟨0, by omega⟩ ω *
      doobInc (unif4 K) filtParity4 (parityObs (K := K)) ⟨0, by omega⟩ ω) = (1 : K) / 4 := by
  have h4inv : (4 : K) * 4⁻¹ = 1 := Lean.Grind.Field.mul_inv_cancel four_ne_zero
  have h2inv : (2 : K) * 2⁻¹ = 1 := Lean.Grind.Field.mul_inv_cancel two_ne_zero
  have h01 := Lean.Grind.OrderedRing.zero_lt_one (R := K)
  have h2q_ne : (2 : K) * (1 / 4) ≠ 0 := by
    rw [Lean.Grind.Field.div_eq_mul_inv]; intro heq
    have h1 := congrArg (· * 4) heq
    have h2 : (2 : K) * (1 * 4⁻¹) * 4 = 2 := by
      have : (2 : K) * (1 * 4⁻¹) * 4 = 2 * (4 * 4⁻¹) := by grind
      rw [this, h4inv]; grind
    rw [h2] at h1; grind
  have htv2 : tvDist (coordMarginal (parityCondZero K) ⟨1, by omega⟩)
      (coordMarginal (parityCondOne K) ⟨1, by omega⟩) = 0 := by
    have heq : ∀ b : Fin 2,
        (coordMarginal (parityCondZero K) ⟨1, by omega⟩).w b =
        (coordMarginal (parityCondOne K) ⟨1, by omega⟩).w b := by
      intro b; match b with
      | ⟨0, _⟩ =>
        unfold coordMarginal; dsimp; rw [fsum4, fsum4]
        simp [parityCoord, parityCondZero, parityCondOne]; grind
      | ⟨1, _⟩ =>
        unfold coordMarginal; dsimp; rw [fsum4, fsum4]
        simp [parityCoord, parityCondZero, parityCondOne]; grind
    unfold tvDist; rw [fsum2, heq ⟨0, by omega⟩, heq ⟨1, by omega⟩]
    have hsub0 : ∀ x : K, x - x = 0 := fun x => by grind
    rw [hsub0, hsub0, kabs_zero, Lean.Grind.Field.div_eq_mul_inv]; grind
  have htv3 : tvDist (coordMarginal (parityCondZero K) ⟨2, by omega⟩)
      (coordMarginal (parityCondOne K) ⟨2, by omega⟩) = 0 := by
    have heq : ∀ b : Fin 2,
        (coordMarginal (parityCondZero K) ⟨2, by omega⟩).w b =
        (coordMarginal (parityCondOne K) ⟨2, by omega⟩).w b := by
      intro b; match b with
      | ⟨0, _⟩ =>
        unfold coordMarginal; dsimp; rw [fsum4, fsum4]
        simp [parityCoord, parityCondZero, parityCondOne]; grind
      | ⟨1, _⟩ =>
        unfold coordMarginal; dsimp; rw [fsum4, fsum4]
        simp [parityCoord, parityCondZero, parityCondOne]; grind
    unfold tvDist; rw [fsum2, heq ⟨0, by omega⟩, heq ⟨1, by omega⟩]
    have hsub0 : ∀ x : K, x - x = 0 := fun x => by grind
    rw [hsub0, hsub0, kabs_zero, Lean.Grind.Field.div_eq_mul_inv]; grind
  have hM1 : ∀ ω : Fin 4,
      doobMart (unif4 K) filtParity4 (parityObs (K := K)) ⟨1, by omega⟩ ω = parityObs ω := by
    intro ω
    have hcm_lo : cellMass (unif4 K) (filtParity4.cell ⟨1, by omega⟩) ⟨0, by omega⟩ = 2 * (1 / 4) := by
      unfold cellMass; rw [fsum4]; dsimp [unif4, filtParity4, parityCoord]; grind
    have hcm_hi : cellMass (unif4 K) (filtParity4.cell ⟨1, by omega⟩) ⟨2, by omega⟩ = 2 * (1 / 4) := by
      unfold cellMass; rw [fsum4]; dsimp [unif4, filtParity4, parityCoord]; grind
    match ω with
    | ⟨0, _⟩ =>
      unfold doobMart condExp; rw [hcm_lo, my_if_neg h2q_ne, fsum4]
      have c1 : filtParity4.cell ⟨1, by omega⟩ ⟨1, by omega⟩ = filtParity4.cell ⟨1, by omega⟩ ⟨0, by omega⟩ := rfl
      have c2 : filtParity4.cell ⟨1, by omega⟩ ⟨2, by omega⟩ ≠ filtParity4.cell ⟨1, by omega⟩ ⟨0, by omega⟩ := by
        simp [filtParity4, parityCoord]
      have c3 : filtParity4.cell ⟨1, by omega⟩ ⟨3, by omega⟩ ≠ filtParity4.cell ⟨1, by omega⟩ ⟨0, by omega⟩ := by
        simp [filtParity4, parityCoord]
      rw [my_if_pos rfl, my_if_pos c1, my_if_neg c2, my_if_neg c3]
      dsimp [unif4, parityObs]
      have hnum : (1 : K) / 4 * 1 + 1 / 4 * 1 + 0 + 0 = 2 * (1 / 4) := by grind
      rw [hnum, div_self_eq_one h2q_ne]
    | ⟨1, _⟩ =>
      have hc : filtParity4.cell ⟨1, by omega⟩ ⟨1, by omega⟩ = filtParity4.cell ⟨1, by omega⟩ ⟨0, by omega⟩ := rfl
      unfold doobMart; rw [condExp_measurable (unif4 K) _ _ hc]
      unfold condExp; rw [hcm_lo, my_if_neg h2q_ne, fsum4]
      have c2 : filtParity4.cell ⟨1, by omega⟩ ⟨2, by omega⟩ ≠ filtParity4.cell ⟨1, by omega⟩ ⟨0, by omega⟩ := by
        simp [filtParity4, parityCoord]
      have c3 : filtParity4.cell ⟨1, by omega⟩ ⟨3, by omega⟩ ≠ filtParity4.cell ⟨1, by omega⟩ ⟨0, by omega⟩ := by
        simp [filtParity4, parityCoord]
      rw [my_if_pos rfl, my_if_pos hc, my_if_neg c2, my_if_neg c3]
      dsimp [unif4, parityObs]
      have hnum : (1 : K) / 4 * 1 + 1 / 4 * 1 + 0 + 0 = 2 * (1 / 4) := by grind
      rw [hnum, div_self_eq_one h2q_ne]
    | ⟨2, _⟩ =>
      unfold doobMart condExp; rw [hcm_hi, my_if_neg h2q_ne, fsum4]
      have c0 : filtParity4.cell ⟨1, by omega⟩ ⟨0, by omega⟩ ≠ filtParity4.cell ⟨1, by omega⟩ ⟨2, by omega⟩ := by
        simp [filtParity4, parityCoord]
      have c1 : filtParity4.cell ⟨1, by omega⟩ ⟨1, by omega⟩ ≠ filtParity4.cell ⟨1, by omega⟩ ⟨2, by omega⟩ := by
        simp [filtParity4, parityCoord]
      have c3 : filtParity4.cell ⟨1, by omega⟩ ⟨3, by omega⟩ = filtParity4.cell ⟨1, by omega⟩ ⟨2, by omega⟩ := rfl
      rw [my_if_neg c0, my_if_neg c1, my_if_pos rfl, my_if_pos c3]
      dsimp [unif4, parityObs]
      rw [Lean.Grind.Field.div_eq_mul_inv]; grind
    | ⟨3, _⟩ =>
      have hc : filtParity4.cell ⟨1, by omega⟩ ⟨3, by omega⟩ = filtParity4.cell ⟨1, by omega⟩ ⟨2, by omega⟩ := rfl
      unfold doobMart; rw [condExp_measurable (unif4 K) _ _ hc]
      unfold condExp; rw [hcm_hi, my_if_neg h2q_ne, fsum4]
      have c0 : filtParity4.cell ⟨1, by omega⟩ ⟨0, by omega⟩ ≠ filtParity4.cell ⟨1, by omega⟩ ⟨2, by omega⟩ := by
        simp [filtParity4, parityCoord]
      have c1 : filtParity4.cell ⟨1, by omega⟩ ⟨1, by omega⟩ ≠ filtParity4.cell ⟨1, by omega⟩ ⟨2, by omega⟩ := by
        simp [filtParity4, parityCoord]
      rw [my_if_neg c0, my_if_neg c1, my_if_pos rfl, my_if_pos hc]
      dsimp [unif4, parityObs]
      rw [Lean.Grind.Field.div_eq_mul_inv]; grind
  have hmean : expVal (unif4 K) (parityObs (K := K)) = (1 : K) / 2 := by
    unfold expVal; rw [fsum4]; dsimp [unif4, parityObs]
    rw [Lean.Grind.Field.div_eq_mul_inv, Lean.Grind.Field.div_eq_mul_inv]
    have h42 : (2 : K) * 4⁻¹ = 2⁻¹ := by
      have h1 : (2 : K) * 4⁻¹ * 2 = 4 * 4⁻¹ := by grind
      rw [h4inv] at h1; have h2 := congrArg (· * 2⁻¹) h1
      have hL : (2 : K) * 4⁻¹ * 2 * 2⁻¹ = 2 * 4⁻¹ := by
        have : (2 : K) * 4⁻¹ * 2 * 2⁻¹ = 2 * 4⁻¹ * (2 * 2⁻¹) := by grind
        rw [this, h2inv]; grind
      rw [hL] at h2; grind
    grind
  refine ⟨htv2, htv3, ?_, ?_⟩
  · rw [hM1 ⟨0, by omega⟩, hM1 ⟨2, by omega⟩]
    dsimp [parityObs]; rw [kabs_of_nonneg (by grind)]; grind
  · have hInc : ∀ ω : Fin 4,
        doobInc (unif4 K) filtParity4 (parityObs (K := K)) ⟨0, by omega⟩ ω =
        parityObs ω - (1 : K) / 2 := by
      intro ω; unfold doobInc
      have hs : (⟨0, by omega⟩ : Fin 3).succ = ⟨1, by omega⟩ := Fin.ext rfl
      have hc : (⟨0, by omega⟩ : Fin 3).castSucc = ⟨0, by omega⟩ := Fin.ext rfl
      rw [hs, hc, hM1 ω, doobMart_zero (unif4 K) filtParity4 (parityObs (K := K)) ω, hmean]
    have hsq : ∀ ω : Fin 4,
        doobInc (unif4 K) filtParity4 (parityObs (K := K)) ⟨0, by omega⟩ ω *
        doobInc (unif4 K) filtParity4 (parityObs (K := K)) ⟨0, by omega⟩ ω = (1 : K) / 4 := by
      intro ω; rw [hInc ω]
      have hq : ((1 : K) / 2) * ((1 : K) / 2) = (1 : K) / 4 := by
        rw [Lean.Grind.Field.div_eq_mul_inv, Lean.Grind.Field.div_eq_mul_inv]
        have h42 : (4 : K) * (2⁻¹ * 2⁻¹) = 1 := by
          have : (4 : K) * (2⁻¹ * 2⁻¹) = (2 * 2⁻¹) * (2 * 2⁻¹) := by grind
          rw [this, h2inv]; grind
        have h1 := congrArg (· * 4⁻¹) h42
        have hL : (4 : K) * (2⁻¹ * 2⁻¹) * 4⁻¹ = 2⁻¹ * 2⁻¹ := by
          have : (4 : K) * (2⁻¹ * 2⁻¹) * 4⁻¹ = (4 * 4⁻¹) * (2⁻¹ * 2⁻¹) := by grind
          rw [this, h4inv]; grind
        rw [hL] at h1; grind
      match ω with
      | ⟨0, _⟩ => dsimp [parityObs]; rw [← hq]; rw [Lean.Grind.Field.div_eq_mul_inv]; grind
      | ⟨1, _⟩ => dsimp [parityObs]; rw [← hq]; rw [Lean.Grind.Field.div_eq_mul_inv]; grind
      | ⟨2, _⟩ => dsimp [parityObs]; rw [← hq]; grind
      | ⟨3, _⟩ => dsimp [parityObs]; rw [← hq]; grind
    have hcongr : (fun ω : Fin 4 =>
        doobInc (unif4 K) filtParity4 (parityObs (K := K)) ⟨0, by omega⟩ ω *
        doobInc (unif4 K) filtParity4 (parityObs (K := K)) ⟨0, by omega⟩ ω) = (fun _ => (1 : K) / 4) :=
      funext hsq
    rw [hcongr, expVal_const]

/-- Theorem 54: Joint-Suffix Marton–Samson Coupling Rescue Theorem on the 3-Spin Parity-Switch Model:
    for EVERY valid joint coupling `π ∈ Π(L(· | X_1 = 0), L(· | X_1 = 1))`, the sum of
    joint coordinate disagreement probabilities satisfies
    `P_π(Y_2 ≠ Z_2) + P_π(Y_3 ≠ Z_3) ≥ 1 = osc̃_0(F)`,
    certifying that the true joint-suffix coupling matrix `Γ^{joint}` strictly dominates
    `osc̃_0(F)` precisely where coordinate-wise marginal TV collapses to `0`. -/
theorem joint_suffix_coupling_rescues_parity_switch
    (π : JointCoupling (parityCondZero K) (parityCondOne K)) :
    (1 : K) ≤
      fsum (fun u => fsum (fun v =>
        if parityCoord u ⟨1, by omega⟩ = parityCoord v ⟨1, by omega⟩ then 0 else π.π u v)) +
      fsum (fun u => fsum (fun v =>
        if parityCoord u ⟨2, by omega⟩ = parityCoord v ⟨2, by omega⟩ then 0 else π.π u v)) := by
  -- Every pair (u, v) with π u v > 0 must have u ∈ {0, 1} and v ∈ {2, 3}
  have hpi_zero_u : ∀ u v : Fin 4, ¬(u.val < 2) → π.π u v = 0 := by
    intro u v hu
    have hle := single_le_fsum (f := fun v' => π.π u v') (fun v' => π.π_nonneg u v') v
    have hm := π.marg_left u
    dsimp [parityCondZero] at hm
    rw [my_if_neg hu] at hm
    have hnn := π.π_nonneg u v
    grind
  have hpi_zero_v : ∀ u v : Fin 4, v.val < 2 → π.π u v = 0 := by
    intro u v hv
    have hle := single_le_fsum (f := fun u' => π.π u' v) (fun u' => π.π_nonneg u' v) u
    have hm := π.marg_right v
    dsimp [parityCondOne] at hm
    rw [my_if_pos hv] at hm
    have hnn := π.π_nonneg u v
    grind
  have htotal : fsum (fun u : Fin 4 => fsum (fun v : Fin 4 => π.π u v)) = 1 := by
    have h1 : fsum (fun u : Fin 4 => fsum (fun v : Fin 4 => π.π u v)) =
        fsum (fun u : Fin 4 => (parityCondZero K).w u) :=
      fsum_congr (fun u => π.marg_left u)
    rw [h1, (parityCondZero K).w_sum_one]
  rw [← htotal, ← fsum_add]
  apply fsum_le_fsum; intro u
  rw [← fsum_add]
  apply fsum_le_fsum; intro v
  by_cases hu : u.val < 2
  · by_cases hv : v.val < 2
    · rw [hpi_zero_v u v hv]; split <;> split <;> grind
    · -- Here u ∈ {0, 1} and v ∈ {2, 3}: on EVERY such pair, either coord 1 or coord 2 differs!
      have hdis : parityCoord u ⟨1, by omega⟩ ≠ parityCoord v ⟨1, by omega⟩ ∨
                  parityCoord u ⟨2, by omega⟩ ≠ parityCoord v ⟨2, by omega⟩ := by
        rcases u with ⟨uv, huv⟩
        rcases v with ⟨vv, hvv⟩
        dsimp at hu hv
        have huv_cases : uv = 0 ∨ uv = 1 := by omega
        have hvv_cases : vv = 2 ∨ vv = 3 := by omega
        rcases huv_cases with rfl | rfl <;> rcases hvv_cases with rfl | rfl
        · exact Or.inr (by simp [parityCoord])
        · exact Or.inl (by simp [parityCoord])
        · exact Or.inl (by simp [parityCoord])
        · exact Or.inr (by simp [parityCoord])
      have hnn := π.π_nonneg u v
      rcases hdis with h1 | h2
      · rw [my_if_neg h1]; split <;> grind
      · rw [my_if_neg h2]; split <;> grind
  · rw [hpi_zero_u u v hu]; split <;> split <;> grind

/-- Theorem 55: Unbounded volume-factor refutation of any universal measure-independent constant `C`:
    for any proposed constant `C ≥ 0`, choosing `N` spins with `N > C` makes the maximally
    correlated `N`-spin variance `N² / 4` strictly exceed `(C / 4) · N`. -/
theorem v1_unbounded_volume_violation (C : K) (N : Nat) (hN : C < knat (K := K) N)
    (hN_pos : 1 ≤ N) :
    C * (knat (K := K) N / 4) < (knat (K := K) N * knat (K := K) N) / 4 := by
  have hNp : (0 : K) < knat (K := K) N := natCast_pos (by omega)
  have h4inv_pos : (0 : K) < (4 : K)⁻¹ := inv_pos_of four_pos
  have hq_pos : (0 : K) < knat (K := K) N / 4 := by
    rw [Lean.Grind.Field.div_eq_mul_inv]; exact mul_pos_of hNp h4inv_pos
  have hmul := Lean.Grind.OrderedRing.mul_lt_mul_of_pos_right hN hq_pos
  have hR : knat (K := K) N * (knat (K := K) N / 4) = (knat (K := K) N * knat (K := K) N) / 4 := by
    rw [Lean.Grind.Field.div_eq_mul_inv, Lean.Grind.Field.div_eq_mul_inv]; grind
  rw [hR] at hmul; exact hmul

end RefutationsOfV1

section ConditionalPolymerClosure

variable {K : Type} [Lean.Grind.Field K] [LE K] [LT K]
  [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [Lean.Grind.OrderedRing K]

/-- Theorem 56: Exact lattice-animal geometric polymer localization ceiling:
    if `0 ≤ q < 1` (with `q = C_anim · e^{-κ}`) and single-link oscillation is bounded by
    `C_osc · 2^{-2k} · ∑_{m=1}^N q^m`, then `osc_e(V_k^{irr}) ≤ (C_osc · q / (1 - q)) · 2^{-2k}`
    uniformly in polymer size cutoff `N`. -/
theorem geometric_polymer_series_bound (q : K) (hq0 : 0 ≤ q) (hq1 : q < 1) (N : Nat) :
    fsum (fun m : Fin N => kpow q (m.val + 1)) ≤ q / (1 - q) := by
  have hpull : fsum (fun m : Fin N => kpow q (m.val + 1)) =
      q * fsum (fun m : Fin N => kpow q m.val) := by
    rw [← fsum_const_mul]
    apply fsum_congr; intro m
    change kpow q m.val * q = q * kpow q m.val
    exact Lean.Grind.CommSemiring.mul_comm _ _
  rw [hpull]
  have hg := geom_sum_le_inv q hq0 hq1 N
  have hmul := mul_le_mul_of_nonneg_left hg hq0
  have hR : q * (1 / (1 - q)) = q / (1 - q) := by
    rw [Lean.Grind.Field.div_eq_mul_inv, Lean.Grind.Field.div_eq_mul_inv]; grind
  rw [hR] at hmul; exact hmul

/-- Theorem 57: Exact 4D scale cancellation: with `M_k = 4 · V_phys · 16^k` links and
    per-link oscillation factor `((1/4)^k)² = (1/16)^k`, the scale factor cancels identically:
    `4 · V_phys · 16^k · ((1/4)^k)² = 4 · V_phys` for every RG scale `k : Nat`. -/
theorem four_dim_exact_scale_cancellation (V_phys : K) (k : Nat) :
    4 * V_phys * kpow (16 : K) k * (kpow ((1 : K) / 4) k * kpow ((1 : K) / 4) k) =
    4 * V_phys := by
  have h4inv : (4 : K) * 4⁻¹ = 1 := Lean.Grind.Field.mul_inv_cancel four_ne_zero
  have hcancel : ∀ n : Nat,
      kpow (16 : K) n * (kpow ((1 : K) / 4) n * kpow ((1 : K) / 4) n) = 1 := by
    intro n
    induction n with
    | zero => simp only [kpow]; grind
    | succ n ih =>
      have h1 : kpow (16 : K) (n + 1) = kpow (16 : K) n * 16 := rfl
      have h2 : kpow ((1 : K) / 4) (n + 1) = kpow ((1 : K) / 4) n * (1 / 4) := rfl
      rw [h1, h2]
      have hstep : (16 : K) * ((1 : K) / 4 * ((1 : K) / 4)) = 1 := by
        rw [Lean.Grind.Field.div_eq_mul_inv]
        have : (16 : K) * (1 * 4⁻¹ * (1 * 4⁻¹)) = (4 * 4⁻¹) * (4 * 4⁻¹) := by grind
        rw [this, h4inv]; grind
      have hrearr : kpow (16 : K) n * 16 *
          (kpow ((1 : K) / 4) n * (1 / 4) * (kpow ((1 : K) / 4) n * (1 / 4))) =
          (kpow (16 : K) n * (kpow ((1 : K) / 4) n * kpow ((1 : K) / 4) n)) *
          (16 * ((1 / 4) * (1 / 4))) := by grind
      rw [hrearr, ih, hstep]; grind
  have hassoc : 4 * V_phys * kpow (16 : K) k *
      (kpow ((1 : K) / 4) k * kpow ((1 : K) / 4) k) =
      (4 * V_phys) * (kpow (16 : K) k * (kpow ((1 : K) / 4) k * kpow ((1 : K) / 4) k)) := by grind
  rw [hassoc, hcancel k]; grind

/-- Theorem 58: General `(d, Δ)` scaling dichotomy: for dimension `d` (`M_k ∝ (2^d)^k`)
    and oscillation irrelevance exponent `Δ` (`osc_e ∝ (2^{-Δ})^k`), the combined
    scale factor `(2^d)^k · ((2^{-Δ})^k)²` equals `1` if `d = 2 Δ`, is `≤ 1` if `d ≤ 2 Δ`,
    and is `≥ 2^k` (UV divergent) if `d ≥ 2 Δ + 1`. -/
theorem dim_scaling_exponent_dichotomy (d Δ k : Nat) :
    let factor : K := kpow (kpow (2 : K) d) k *
      (kpow (1 / kpow (2 : K) Δ) k * kpow (1 / kpow (2 : K) Δ) k)
    (d = 2 * Δ → factor = 1) ∧
    (d ≤ 2 * Δ → factor ≤ 1) ∧
    (2 * Δ + 1 ≤ d → kpow (2 : K) k ≤ factor) := by
  intro factor
  have hpow_add : ∀ a b : Nat, kpow (2 : K) (a + b) = kpow (2 : K) a * kpow (2 : K) b := by
    intro a b; induction b with
    | zero => simp only [kpow]; grind
    | succ b ihb =>
      have : a + (b + 1) = (a + b) + 1 := by omega
      rw [this]; change kpow (2 : K) (a + b) * 2 = kpow (2 : K) a * (kpow (2 : K) b * 2)
      rw [ihb]; grind
  have h2Δ_pos : (0 : K) < kpow (2 : K) Δ := kpow_pos two_pos Δ
  have h2Δ_ne : kpow (2 : K) Δ ≠ 0 := by grind
  have h2Δ_inv : kpow (2 : K) Δ * (kpow (2 : K) Δ)⁻¹ = 1 := Lean.Grind.Field.mul_inv_cancel h2Δ_ne
  have hbase : kpow (2 : K) (2 * Δ) * ((1 / kpow (2 : K) Δ) * (1 / kpow (2 : K) Δ)) = 1 := by
    have h2 : 2 * Δ = Δ + Δ := by omega
    rw [h2, hpow_add, Lean.Grind.Field.div_eq_mul_inv]
    have : kpow (2 : K) Δ * kpow (2 : K) Δ * (1 * (kpow (2 : K) Δ)⁻¹ * (1 * (kpow (2 : K) Δ)⁻¹)) =
        (kpow (2 : K) Δ * (kpow (2 : K) Δ)⁻¹) * (kpow (2 : K) Δ * (kpow (2 : K) Δ)⁻¹) := by grind
    rw [this, h2Δ_inv]; grind
  have hfac_pow : factor = kpow (kpow (2 : K) d * ((1 / kpow (2 : K) Δ) * (1 / kpow (2 : K) Δ))) k := by
    dsimp [factor]
    induction k with
    | zero => simp only [kpow]; grind
    | succ k ih =>
      have h1 : kpow (kpow (2 : K) d) (k + 1) = kpow (kpow (2 : K) d) k * kpow (2 : K) d := rfl
      have h2 : kpow (1 / kpow (2 : K) Δ) (k + 1) =
          kpow (1 / kpow (2 : K) Δ) k * (1 / kpow (2 : K) Δ) := rfl
      have h3 : kpow (kpow (2 : K) d * ((1 / kpow (2 : K) Δ) * (1 / kpow (2 : K) Δ))) (k + 1) =
          kpow (kpow (2 : K) d * ((1 / kpow (2 : K) Δ) * (1 / kpow (2 : K) Δ))) k *
          (kpow (2 : K) d * ((1 / kpow (2 : K) Δ) * (1 / kpow (2 : K) Δ))) := rfl
      rw [h1, h2, h3, ← ih]; grind
  have hpow_mono : ∀ {a b : K} (ha : 0 ≤ a) (hab : a ≤ b) (n : Nat), kpow a n ≤ kpow b n := by
    intro a b ha hab n
    induction n with
    | zero => simp only [kpow]; grind
    | succ n ih =>
      change kpow a n * a ≤ kpow b n * b
      have h1 := mul_le_mul_of_nonneg_right ih ha
      have h2 := mul_le_mul_of_nonneg_left hab (kpow_nonneg (by grind : 0 ≤ b) n)
      grind
  have hpow2_mono : ∀ {a b : Nat}, a ≤ b → kpow (2 : K) a ≤ kpow (2 : K) b := by
    intro a b hab
    have hsplit : b = a + (b - a) := by omega
    rw [hsplit, hpow_add]
    have h1 := kpow_two_ge_succ (K := K) (b - a)
    have hpos := kpow_pos (K := K) two_pos a
    have hmul := mul_le_mul_of_nonneg_left h1 (by grind : 0 ≤ kpow (2 : K) a)
    grind
  have hinv_sq_nn : (0 : K) ≤ (1 / kpow (2 : K) Δ) * (1 / kpow (2 : K) Δ) := sq_nonneg _
  refine ⟨?_, ?_, ?_⟩
  · intro heq; rw [hfac_pow, heq, hbase]
    clear factor hfac_pow; induction k with
    | zero => rfl
    | succ k ih => change kpow (1 : K) k * 1 = 1; rw [ih]; grind
  · intro hle
    rw [hfac_pow]
    have hstep : kpow (2 : K) d * ((1 / kpow (2 : K) Δ) * (1 / kpow (2 : K) Δ)) ≤ 1 := by
      have hmul := mul_le_mul_of_nonneg_right (hpow2_mono hle) hinv_sq_nn
      rw [hbase] at hmul; exact hmul
    have hnn : 0 ≤ kpow (2 : K) d * ((1 / kpow (2 : K) Δ) * (1 / kpow (2 : K) Δ)) :=
      mul_nonneg_of (by have := kpow_pos (K := K) two_pos d; grind) hinv_sq_nn
    have h1 : kpow (1 : K) k = 1 := by
      clear factor hfac_pow; induction k with
      | zero => rfl
      | succ k ih => change kpow (1 : K) k * 1 = 1; rw [ih]; grind
    have hmono := hpow_mono hnn hstep k
    rw [h1] at hmono; exact hmono
  · intro hge
    rw [hfac_pow]
    have hstep : (2 : K) ≤ kpow (2 : K) d * ((1 / kpow (2 : K) Δ) * (1 / kpow (2 : K) Δ)) := by
      have hle2 : kpow (2 : K) (2 * Δ + 1) ≤ kpow (2 : K) d := hpow2_mono hge
      have hmul := mul_le_mul_of_nonneg_right hle2 hinv_sq_nn
      have heq2 : kpow (2 : K) (2 * Δ + 1) * ((1 / kpow (2 : K) Δ) * (1 / kpow (2 : K) Δ)) = 2 := by
        change (kpow (2 : K) (2 * Δ) * 2) * ((1 / kpow (2 : K) Δ) * (1 / kpow (2 : K) Δ)) = 2
        have hre : kpow (2 : K) (2 * Δ) * 2 * ((1 / kpow (2 : K) Δ) * (1 / kpow (2 : K) Δ)) =
            2 * (kpow (2 : K) (2 * Δ) * ((1 / kpow (2 : K) Δ) * (1 / kpow (2 : K) Δ))) := by grind
        rw [hre, hbase]; grind
      rw [heq2] at hmul; exact hmul
    exact hpow_mono (by have := two_pos (K := K); grind) hstep k

/-- Theorem 59: Geometric exposure-tree coupling discharge: if at most `b^r` vertices lie at
    graph distance `r` and conditional coupling decays as `C_0 · ρ^r` with `0 ≤ b · ρ < 1`
    (`0 ≤ C_0`), then the shell sum is uniformly bounded by `C_0 / (1 - b ρ)` for every depth `R`. -/
theorem exposure_tree_geometric_gamma_bound (C0 b ρ : K) (hC0 : 0 ≤ C0)
    (hbr0 : 0 ≤ b * ρ) (hbr1 : b * ρ < 1) (R : Nat) :
    fsum (fun r : Fin R => C0 * kpow (b * ρ) r.val) ≤ C0 / (1 - b * ρ) := by
  rw [fsum_const_mul]
  have hg := geom_sum_le_inv (b * ρ) hbr0 hbr1 R
  have hmul := mul_le_mul_of_nonneg_left hg hC0
  have hR : C0 * (1 / (1 - b * ρ)) = C0 / (1 - b * ρ) := by
    rw [Lean.Grind.Field.div_eq_mul_inv, Lean.Grind.Field.div_eq_mul_inv]; grind
  rw [hR] at hmul; exact hmul

/-- Theorem 60: Main Conditional Scale-Uniform Polymer-Remainder Doob Influence Bound
    (v2 rigorous conditional replacement of v1 Theorem 1.2):
    Under `(A1)–(A2)` (`c_e ≤ (C_osc · q / (1 - q)) · (1/4)^k` on `M_k = 4 · V_phys · 16^k` links)
    and conditional Marton–Samson decoupling `(H-DEC-Γ)` (`R(Γ) ≤ Λ_row`, `C(Γ) ≤ Λ_col`),
    `σ_{ν}(V_k^{irr})² ≤ Λ_row · Λ_col · V_phys · (C_osc · q / (1 - q))²`
    uniformly in RG scale `k : Nat` and interpolation `t ∈ [0, 1]`. -/
theorem conditional_polymer_doob_bound {Ω M : Nat} (μ : FinProb Ω K)
    (coord : Fin Ω → Fin M → Nat) (ℱ : ExposureFiltration Ω M)
    (G : GammaCouplingMatrix μ coord ℱ) (V_irr : Fin Ω → K) (c : Fin M → K)
    (hV : IsHammingLipschitz coord V_irr c)
    (Λ_row Λ_col V_phys C_osc q : K) (k : Nat)
    (hΛr : ∀ i, fsum (fun j => G.Γ i j) ≤ Λ_row)
    (hΛc : ∀ j, fsum (fun i => G.Γ i j) ≤ Λ_col)
    (hΛr_nn : 0 ≤ Λ_row) (hΛc_nn : 0 ≤ Λ_col)
    (hC_nn : 0 ≤ C_osc) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hM_eq : knat (K := K) M = 4 * V_phys * kpow (16 : K) k)
    (hosc : ∀ e : Fin M, c e ≤ (C_osc * q / (1 - q)) * kpow ((1 : K) / 4) k) :
    doobSeminormSq μ ℱ V_irr ≤
    Λ_row * Λ_col * V_phys * ((C_osc * q / (1 - q)) * (C_osc * q / (1 - q))) := by
  have hvar := gamma_schur_variance_bound μ coord ℱ G V_irr c hV Λ_row Λ_col hΛr hΛc
  rw [doob_variance_quadvar_identity μ ℱ V_irr] at hvar
  let B : K := (C_osc * q / (1 - q)) * kpow ((1 : K) / 4) k
  have hB_nn : 0 ≤ B := mul_nonneg_of
    (div_nonneg_of (mul_nonneg_of hC_nn hq0) (by grind))
    (kpow_nonneg (div_nonneg_of (by have := Lean.Grind.OrderedRing.zero_lt_one (R := K); grind)
      (by have := four_pos (K := K); grind)) k)
  have hl2_le : l2NormSq c ≤ knat (K := K) M * (B * B) := by
    unfold l2NormSq
    have hterm : ∀ e : Fin M, c e * c e ≤ B * B := by
      intro e
      have h1 := mul_le_mul_of_nonneg_left (hosc e) (hV.1 e)
      have h2 := mul_le_mul_of_nonneg_right (hosc e) hB_nn
      grind
    have hsum_le := fsum_le_fsum hterm
    have hconst : fsum (fun _ : Fin M => B * B) = knat (K := K) M * (B * B) := by
      have hones : ∀ m : Nat, fsum (fun _ : Fin m => B * B) = knat (K := K) m * (B * B) := by
        intro m; induction m with
        | zero => simp only [fsum, knat]; grind
        | succ m ihm => simp only [fsum, knat]; rw [ihm]; grind
      exact hones M
    rw [hconst] at hsum_le; exact hsum_le
  have hcancel : knat (K := K) M * (B * B) =
      4 * V_phys * ((C_osc * q / (1 - q)) * (C_osc * q / (1 - q))) := by
    rw [hM_eq]; dsimp [B]
    have hre : 4 * V_phys * kpow (16 : K) k *
        (C_osc * q / (1 - q) * kpow ((1 : K) / 4) k *
         (C_osc * q / (1 - q) * kpow ((1 : K) / 4) k)) =
        (4 * V_phys * kpow (16 : K) k *
         (kpow ((1 : K) / 4) k * kpow ((1 : K) / 4) k)) *
        ((C_osc * q / (1 - q)) * (C_osc * q / (1 - q))) := by grind
    rw [hre, four_dim_exact_scale_cancellation V_phys k]
  rw [hcancel] at hl2_le
  have hmul := mul_le_mul_of_nonneg_left hl2_le (mul_nonneg_of hΛr_nn hΛc_nn)
  have hdiv := div_le_div_of_nonneg_right (c := 4) hmul (by have := four_pos (K := K); grind)
  have hR : Λ_row * Λ_col * (4 * V_phys * ((C_osc * q / (1 - q)) * (C_osc * q / (1 - q)))) / 4 =
      Λ_row * Λ_col * V_phys * ((C_osc * q / (1 - q)) * (C_osc * q / (1 - q))) := by
    have hre : Λ_row * Λ_col * (4 * V_phys * ((C_osc * q / (1 - q)) * (C_osc * q / (1 - q)))) =
        (Λ_row * Λ_col * V_phys * ((C_osc * q / (1 - q)) * (C_osc * q / (1 - q)))) * 4 := by grind
    rw [hre, mul_div_cancel_right four_ne_zero]
  rw [hR] at hdiv
  grind

/-- Theorem 61: Exposure-tree specialization of Theorem 60: when `(H-DEC-Γ)` is discharged
    by geometric decay along an exposure tree with `0 ≤ b ρ < 1` (`Λ_row = Λ_col = C_0 / (1 - b ρ)`),
    `σ_ν(V_k^{irr})² ≤ (C_0 / (1 - b ρ))² · V_phys · (C_osc · q / (1 - q))²`. -/
theorem conditional_polymer_tree_corollary {Ω M : Nat} (μ : FinProb Ω K)
    (coord : Fin Ω → Fin M → Nat) (ℱ : ExposureFiltration Ω M)
    (G : GammaCouplingMatrix μ coord ℱ) (V_irr : Fin Ω → K) (c : Fin M → K)
    (hV : IsHammingLipschitz coord V_irr c)
    (C0 b ρ V_phys C_osc q : K) (k : Nat)
    (hC0 : 0 ≤ C0) (hbr1 : b * ρ < 1)
    (hΛr : ∀ i, fsum (fun j => G.Γ i j) ≤ C0 / (1 - b * ρ))
    (hΛc : ∀ j, fsum (fun i => G.Γ i j) ≤ C0 / (1 - b * ρ))
    (hC_nn : 0 ≤ C_osc) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hM_eq : knat (K := K) M = 4 * V_phys * kpow (16 : K) k)
    (hosc : ∀ e : Fin M, c e ≤ (C_osc * q / (1 - q)) * kpow ((1 : K) / 4) k) :
    doobSeminormSq μ ℱ V_irr ≤
    (C0 / (1 - b * ρ)) * (C0 / (1 - b * ρ)) * V_phys *
      ((C_osc * q / (1 - q)) * (C_osc * q / (1 - q))) := by
  have hΛ_nn : 0 ≤ C0 / (1 - b * ρ) := div_nonneg_of hC0 (by grind)
  exact conditional_polymer_doob_bound μ coord ℱ G V_irr c hV
    (C0 / (1 - b * ρ)) (C0 / (1 - b * ρ)) V_phys C_osc q k
    hΛr hΛc hΛ_nn hΛ_nn hC_nn hq0 hq1 hM_eq hosc

/-- Theorem 62: Conditional Duhamel covariance interface: combining the measure-independent
    covariance bound `Cov(f, V)² ≤ σ(f)² · σ(V)²` with `(H-DEC-Γ)` (`σ(V)² ≤ C_V²`) and
    blocking contraction `(H-LIP)` (`σ(f)² ≤ (C_lip · (1/4)^k)²`) yields
    `|Cov(f, V)| ≤ C_lip · C_V · (1/4)^k`. -/
theorem conditional_duhamel_covariance_step {Ω T : Nat} (μ : FinProb Ω K)
    (ℱ : ExposureFiltration Ω T) (f V : Fin Ω → K)
    (C_lip C_V : K) (k : Nat) (hClip : 0 ≤ C_lip) (hCV : 0 ≤ C_V)
    (hf : doobSeminormSq μ ℱ f ≤ (C_lip * kpow ((1 : K) / 4) k) * (C_lip * kpow ((1 : K) / 4) k))
    (hV : doobSeminormSq μ ℱ V ≤ C_V * C_V) :
    kabs (cov μ f V) ≤ C_lip * C_V * kpow ((1 : K) / 4) k := by
  have hcs := doob_covariance_cauchy_schwarz μ ℱ f V
  have hsf_nn : 0 ≤ doobSeminormSq μ ℱ f :=
    fsum_nonneg (fun t => expVal_nonneg μ (fun ω => sq_nonneg _))
  have hq_nn : 0 ≤ kpow ((1 : K) / 4) k :=
    kpow_nonneg (div_nonneg_of (by have := Lean.Grind.OrderedRing.zero_lt_one (R := K); grind)
      (by have := four_pos (K := K); grind)) k
  let R : K := C_lip * C_V * kpow ((1 : K) / 4) k
  have hR_nn : 0 ≤ R := mul_nonneg_of (mul_nonneg_of hClip hCV) hq_nn
  have hsq_le : cov μ f V * cov μ f V ≤ R * R := by
    have h1 := mul_le_mul_of_nonneg_left hV hsf_nn
    have h2 := mul_le_mul_of_nonneg_right hf (sq_nonneg C_V)
    have hRsq : (C_lip * kpow ((1 : K) / 4) k) * (C_lip * kpow ((1 : K) / 4) k) * (C_V * C_V) =
        R * R := by dsimp [R]; grind
    grind
  -- From a² ≤ R² and R ≥ 0, deduce |a| ≤ R:
  have habs_sq : kabs (cov μ f V) * kabs (cov μ f V) ≤ R * R := by
    rw [kabs_sq]; exact hsq_le
  rcases Std.IsLinearOrder.le_total (kabs (cov μ f V)) R with hle | hgt
  · exact hle
  · have ha_nn := kabs_nonneg (cov μ f V)
    by_cases heq : kabs (cov μ f V) = R
    · rw [heq]; grind
    · have hlt : R < kabs (cov μ f V) := by grind
      have h1 : R * R ≤ R * kabs (cov μ f V) := mul_le_mul_of_nonneg_left (by grind) hR_nn
      have h2 : R * kabs (cov μ f V) < kabs (cov μ f V) * kabs (cov μ f V) :=
        Lean.Grind.OrderedRing.mul_lt_mul_of_pos_right hlt (by grind)
      grind

/-- Theorem 63: Conditional finite-horizon RG–Cauchy geometric tail bound:
    summing one-step perturbations `δ_j ≤ C_step · (1/4)^j` over `j ∈ {k, …, k + m - 1}` yields
    `∑_{j=0}^{m-1} C_step · (1/4)^{k+j} ≤ (4/3) · C_step · (1/4)^k`,
    explicitly conditioned on `(H-DEC-Γ) + (A1)–(A2) + (H-LIP)`. -/
theorem conditional_rg_cauchy_geometric_tail (C_step : K) (hC : 0 ≤ C_step) (k m : Nat) :
    fsum (fun j : Fin m => C_step * kpow ((1 : K) / 4) (k + j.val)) ≤
    ((4 : K) / 3) * C_step * kpow ((1 : K) / 4) k := by
  have h4inv : (4 : K) * 4⁻¹ = 1 := Lean.Grind.Field.mul_inv_cancel four_ne_zero
  have h3pos : (0 : K) < 3 := by have := Lean.Grind.OrderedRing.zero_lt_one (R := K); grind
  have h3ne : (3 : K) ≠ 0 := by grind
  have h3inv : (3 : K) * 3⁻¹ = 1 := Lean.Grind.Field.mul_inv_cancel h3ne
  have hq0 : (0 : K) ≤ (1 : K) / 4 := div_nonneg_of
    (by have := Lean.Grind.OrderedRing.zero_lt_one (R := K); grind)
    (by have := four_pos (K := K); grind)
  have hq1 : (1 : K) / 4 < 1 := by
    rw [Lean.Grind.Field.div_eq_mul_inv]
    have h4lt : (1 : K) < 4 := by have := Lean.Grind.OrderedRing.zero_lt_one (R := K); grind
    have h := Lean.Grind.OrderedRing.mul_lt_mul_of_pos_right h4lt (inv_pos_of four_pos)
    grind
  have hpow_add : ∀ a b : Nat, kpow ((1 : K) / 4) (a + b) =
      kpow ((1 : K) / 4) a * kpow ((1 : K) / 4) b := by
    intro a b; induction b with
    | zero => simp only [kpow]; grind
    | succ b ihb =>
      have : a + (b + 1) = (a + b) + 1 := by omega
      rw [this]; change kpow ((1 : K) / 4) (a + b) * (1 / 4) =
        kpow ((1 : K) / 4) a * (kpow ((1 : K) / 4) b * (1 / 4))
      rw [ihb]; grind
  have hpull : fsum (fun j : Fin m => C_step * kpow ((1 : K) / 4) (k + j.val)) =
      (C_step * kpow ((1 : K) / 4) k) * fsum (fun j : Fin m => kpow ((1 : K) / 4) j.val) := by
    rw [← fsum_const_mul]; apply fsum_congr; intro j; rw [hpow_add]; grind
  rw [hpull]
  have hg := geom_sum_le_inv ((1 : K) / 4) hq0 hq1 m
  have hinv_eq : 1 / (1 - (1 : K) / 4) = (4 : K) / 3 := by
    have hden : 1 - (1 : K) / 4 = 3 * 4⁻¹ := by
      rw [Lean.Grind.Field.div_eq_mul_inv]
      have : (1 : K) = 4 * 4⁻¹ := h4inv.symm
      grind
    have hden_ne : 1 - (1 : K) / 4 ≠ 0 := by grind
    have hcheck : (1 : K) = ((4 : K) / 3) * (1 - (1 : K) / 4) := by
      rw [hden, Lean.Grind.Field.div_eq_mul_inv]
      have : 4 * (3 : K)⁻¹ * (3 * 4⁻¹) = (4 * 4⁻¹) * (3 * 3⁻¹) := by grind
      rw [this, h4inv, h3inv]; grind
    have hcancel := mul_div_cancel_right (a := (4 : K) / 3) hden_ne
    rw [← hcheck] at hcancel; exact hcancel
  rw [hinv_eq] at hg
  have hmul := mul_le_mul_of_nonneg_left hg (mul_nonneg_of hC (kpow_nonneg hq0 k))
  grind

/-- Theorem 64: Quantitative necessity obstruction for `(H-DEC-Γ)`: if coupling amplification
    scales extensively as `‖Γ^{(k)} · 1‖₂² ≥ c_0 · M_k²` (as on the broadcast star at `ρ = 1`
    or Markov chain at critical persistence `ρ → 1⁻`), then despite 4D oscillation decay
    `c_e = C_1 · (1/4)^k`, the `Γ`-amplified bound diverges exponentially as
    `4 · c_0 · V_phys² · C_1² · 16^k` as `k → ∞`. -/
theorem decoupling_failure_uv_divergence (c0 V_phys C1 : K) (k : Nat) :
    let Mk : K := 4 * V_phys * kpow (16 : K) k
    let osc_k : K := C1 * kpow ((1 : K) / 4) k
    (c0 * (Mk * Mk) * (osc_k * osc_k)) / 4 =
    4 * c0 * (V_phys * V_phys) * (C1 * C1) * kpow (16 : K) k := by
  intro Mk osc_k
  dsimp [Mk, osc_k]
  have hcancel := four_dim_exact_scale_cancellation V_phys k
  have hre : c0 * (4 * V_phys * kpow (16 : K) k * (4 * V_phys * kpow (16 : K) k)) *
      (C1 * kpow ((1 : K) / 4) k * (C1 * kpow ((1 : K) / 4) k)) =
      (4 * c0 * (V_phys * V_phys) * (C1 * C1) * kpow (16 : K) k) * 4 *
      (kpow (16 : K) k * (kpow ((1 : K) / 4) k * kpow ((1 : K) / 4) k)) := by grind
  have h4inv : (4 : K) * 4⁻¹ = 1 := Lean.Grind.Field.mul_inv_cancel four_ne_zero
  have hc1 : kpow (16 : K) k * (kpow ((1 : K) / 4) k * kpow ((1 : K) / 4) k) = 1 := by
    have h0 := four_dim_exact_scale_cancellation (K := K) 1 k
    have h4_ne := four_ne_zero (K := K)
    have h1 : 4 * (1 : K) * kpow (16 : K) k * (kpow ((1 : K) / 4) k * kpow ((1 : K) / 4) k) =
        (kpow (16 : K) k * (kpow ((1 : K) / 4) k * kpow ((1 : K) / 4) k)) * 4 := by grind
    rw [h1] at h0
    have h2 := congrArg (· / 4) h0
    rw [mul_div_cancel_right h4_ne] at h2
    have hR : (4 : K) * 1 / 4 = 1 := by
      have : (4 : K) * 1 = 1 * 4 := by grind
      rw [this, mul_div_cancel_right h4_ne]
    rw [hR] at h2; exact h2
  rw [hre, hc1]
  have hmul1 : (4 * c0 * (V_phys * V_phys) * (C1 * C1) * kpow (16 : K) k) * 4 * 1 =
      (4 * c0 * (V_phys * V_phys) * (C1 * C1) * kpow (16 : K) k) * 4 := by grind
  rw [hmul1, mul_div_cancel_right four_ne_zero]

end ConditionalPolymerClosure

end DoobGammaInfluence
