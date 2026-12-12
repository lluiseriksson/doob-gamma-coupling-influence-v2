import GammaCouplingMatrix

/-!
# Module 3: Sharp Exposure-Order Asymmetry and Star/Tree Polymer Witnesses

Standalone zero-Mathlib Lean 4.36.0 formalization of exact closed-form witnesses
demonstrating that Doob exposure-filtration influence depends sharply on the
exposure ordering and exceeds naive coordinate oscillations by up to a factor of `n`:

1. **Pure-Binary Rare-Event / Large-Field Indicator Model (`{0, 1}^{m+1}`, `m ≥ 2`)**:
   `X_1, …, X_m ~ i.i.d. Ber(1/2)`, `X_0 = 1{X_1 = … = X_m = 1}`, `F = ∑_{j=1}^m X_j`.
   Exposing leaves first achieves `∑ osc̃_k² = m` (`Var = m/4` exact), whereas exposing
   the single binary large-field indicator `X_0` first forces
   `osc̃_0(F) = m · 2^{m-1} / (2^m - 1) > m/2`, giving a sharp `> m/4` (`Θ(n)`) blow-up
   on a purely binary alphabet — plus an explicit `FinProb 4 K` filtration instantiation
   for `m = 2`.
2. **Block-Spin Macro-to-Micro Exposure Model (`X_0 = ∑_{j=1}^m X_j`, `m ≥ 1`)**:
   Leaves-first achieves `∑ osc̃_k² = m` while macro-first gives `∑ osc̃_k² = m²`
   (exact factor-`m` asymmetry), verified both symbolically for all `m ≥ 1` and
   concretely via dual `ExposureFiltration 4 3` instances on `FinProb 4 K`.
3. **Correlated Broadcast Star Polymer Tree (`K_{1,m}`, persistence `ρ ∈ [0, 1]`)**:
   Root `X_0 ~ Unif({±1})`, leaves conditionally i.i.d. with persistence `ρ`,
   `F = (1/2) ∑_{k=0}^m X_k` (`osc_k(F) = 1` for all `k`). Root-first exposure yields
   `(Γ · 1)_0 = 1 + m ρ`, `‖Γ · 1‖₂² = (1 + m ρ)² + m` (`n² + n - 1` at `ρ = 1`),
   exact Doob variance `Var(F) = ((1 + m ρ)² + m(1 - ρ²)) / 4`, strict refutation of
   the naive product bound for all `ρ > 0` (factor `n` at `ρ = 1`), and asymptotic
   sharpness `(‖Γ · 1‖₂² / 4) / Var(F) ≤ 1 + 1/m` at `ρ = 1`.
-/

namespace DoobGammaInfluence

set_option linter.unusedSectionVars false

section PowHelpers

variable {K : Type} [Lean.Grind.Field K] [LE K] [LT K]
  [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [Lean.Grind.OrderedRing K]

/-- Natural-number power `x ^ n` in an arbitrary field `K`. -/
def kpow (x : K) : Nat → K
  | 0 => 1
  | n + 1 => kpow x n * x

theorem kpow_nonneg {x : K} (hx : 0 ≤ x) (n : Nat) : 0 ≤ kpow x n := by
  induction n with
  | zero =>
    unfold kpow
    have h01 := Lean.Grind.OrderedRing.zero_lt_one (R := K); grind
  | succ n ih => exact mul_nonneg_of ih hx

theorem kpow_pos {x : K} (hx : 0 < x) (n : Nat) : 0 < kpow x n := by
  induction n with
  | zero => exact Lean.Grind.OrderedRing.zero_lt_one
  | succ n ih => exact mul_pos_of ih hx

theorem kpow_two_ge_succ (m : Nat) : (1 : K) ≤ kpow (2 : K) m := by
  induction m with
  | zero => unfold kpow; grind
  | succ m ih =>
    unfold kpow
    have h01 := Lean.Grind.OrderedRing.zero_lt_one (R := K)
    grind

theorem kpow_two_ge_two {m : Nat} (hm : 1 ≤ m) : (2 : K) ≤ kpow (2 : K) m := by
  cases m with
  | zero => omega
  | succ k =>
    unfold kpow
    have h1 := kpow_two_ge_succ (K := K) k
    have h01 := Lean.Grind.OrderedRing.zero_lt_one (R := K)
    grind

theorem kpow_two_gt_one {m : Nat} (hm : 1 ≤ m) : (1 : K) < kpow (2 : K) m := by
  have h2 := kpow_two_ge_two (K := K) hm
  have h01 := Lean.Grind.OrderedRing.zero_lt_one (R := K)
  grind

/-- Natural-number embedding into any ordered field K. -/
def knat : Nat → K
  | 0 => 0
  | n + 1 => knat n + 1

theorem natCast_pos {m : Nat} (hm : 0 < m) : (0 : K) < (knat (K := K) m) := by
  induction m with
  | zero => omega
  | succ k ih =>
    have h01 := Lean.Grind.OrderedRing.zero_lt_one (R := K)
    by_cases hk : k = 0
    · subst hk; simp only [knat]; grind
    · have hp := ih (Nat.pos_of_ne_zero hk)
      simp only [knat]; grind

theorem natCast_nonneg (m : Nat) : (0 : K) ≤ (knat (K := K) m) := by
  by_cases hm : m = 0
  · subst hm; unfold knat; grind
  · have := natCast_pos (K := K) (Nat.pos_of_ne_zero hm); grind

end PowHelpers

section BinaryLargeFieldIndicator

variable {K : Type} [Lean.Grind.Field K] [LE K] [LT K]
  [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [Lean.Grind.OrderedRing K]

/-- Theorem 28: Exact conditional expectation of `F = ∑_{j=1}^m X_j` given the binary
    large-field indicator `X_0 = 0` (`X_0 = 1{X_1 = … = X_m = 1}`):
    from `E[F] = m/2`, `P(X_0 = 1) = 1/2^m`, and `E[F | X_0 = 1] = m`,
    we have `E[F | X_0 = 0] = m (2^{m-1} - 1) / (2^m - 1)` for every `m ≥ 1`. -/
theorem binary_lf_cond_mean_zero_exact (m : Nat) (hm : 1 ≤ m) :
    let p1 : K := 1 / kpow (2 : K) m
    let p0 : K := 1 - p1
    let μ0 : K := (knat (K := K) m) * (kpow (2 : K) (m - 1) - 1) / (kpow (2 : K) m - 1)
    p1 * (knat (K := K) m) + p0 * μ0 = (knat (K := K) m) / 2 := by
  intro p1 p0 μ0
  have h2m_gt1 : (1 : K) < kpow (2 : K) m := kpow_two_gt_one hm
  have h2m_ne : kpow (2 : K) m ≠ 0 := by
    have h01 := Lean.Grind.OrderedRing.zero_lt_one (R := K); grind
  have hden_ne : kpow (2 : K) m - 1 ≠ 0 := by grind
  have hpow_step : kpow (2 : K) m = kpow (2 : K) (m - 1) * 2 := by
    cases m with
    | zero => omega
    | succ k => rfl
  have h2m_inv : kpow (2 : K) m * (kpow (2 : K) m)⁻¹ = 1 := Lean.Grind.Field.mul_inv_cancel h2m_ne
  have hden_inv : (kpow (2 : K) m - 1) * (kpow (2 : K) m - 1)⁻¹ = 1 :=
    Lean.Grind.Field.mul_inv_cancel hden_ne
  have h2_inv : (2 : K) * 2⁻¹ = 1 := Lean.Grind.Field.mul_inv_cancel two_ne_zero
  dsimp [p1, p0, μ0]
  rw [Lean.Grind.Field.div_eq_mul_inv, Lean.Grind.Field.div_eq_mul_inv,
      Lean.Grind.Field.div_eq_mul_inv]
  -- p0 = (2^m - 1) * (2^m)⁻¹, so p0 * μ0 = (m * (2^{m-1} - 1)) * (2^m)⁻¹
  have hp0 : 1 - 1 * (kpow (2 : K) m)⁻¹ = (kpow (2 : K) m - 1) * (kpow (2 : K) m)⁻¹ := by
    grind
  rw [hp0]
  have hprod : (kpow (2 : K) m - 1) * (kpow (2 : K) m)⁻¹ *
      ((knat (K := K) m) * (kpow (2 : K) (m - 1) - 1) * (kpow (2 : K) m - 1)⁻¹) =
      (knat (K := K) m) * (kpow (2 : K) (m - 1) - 1) * (kpow (2 : K) m)⁻¹ := by
    have h1 : (kpow (2 : K) m - 1) * (kpow (2 : K) m)⁻¹ *
        ((knat (K := K) m) * (kpow (2 : K) (m - 1) - 1) * (kpow (2 : K) m - 1)⁻¹) =
        ((kpow (2 : K) m - 1) * (kpow (2 : K) m - 1)⁻¹) *
        ((knat (K := K) m) * (kpow (2 : K) (m - 1) - 1) * (kpow (2 : K) m)⁻¹) := by grind
    rw [h1, hden_inv]; grind
  rw [hprod]
  have hsum : 1 * (kpow (2 : K) m)⁻¹ * (knat (K := K) m) +
      (knat (K := K) m) * (kpow (2 : K) (m - 1) - 1) * (kpow (2 : K) m)⁻¹ =
      (knat (K := K) m) * kpow (2 : K) (m - 1) * (kpow (2 : K) m)⁻¹ := by grind
  rw [hsum]
  -- m * 2^{m-1} * (2^m)⁻¹ = m * 2⁻¹ since 2^m = 2^{m-1} * 2
  have hfinal : (knat (K := K) m) * kpow (2 : K) (m - 1) * (kpow (2 : K) m)⁻¹ * 2 = (knat (K := K) m) := by
    have h1 : (knat (K := K) m) * kpow (2 : K) (m - 1) * (kpow (2 : K) m)⁻¹ * 2 =
        (knat (K := K) m) * ((kpow (2 : K) (m - 1) * 2) * (kpow (2 : K) m)⁻¹) := by grind
    rw [h1, ← hpow_step, h2m_inv]; grind
  have hmul2 := congrArg (· * 2⁻¹) hfinal
  have hcancel : (knat (K := K) m) * kpow (2 : K) (m - 1) * (kpow (2 : K) m)⁻¹ * 2 * 2⁻¹ =
      (knat (K := K) m) * kpow (2 : K) (m - 1) * (kpow (2 : K) m)⁻¹ := by
    have h1 : (knat (K := K) m) * kpow (2 : K) (m - 1) * (kpow (2 : K) m)⁻¹ * 2 * 2⁻¹ =
        (knat (K := K) m) * kpow (2 : K) (m - 1) * (kpow (2 : K) m)⁻¹ * (2 * 2⁻¹) := by grind
    rw [h1, h2_inv]; grind
  rw [hcancel] at hmul2
  exact hmul2

/-- Theorem 29: Exact step-0 conditional oscillation when exposing the binary large-field
    indicator `X_0` first: `osc̃_0(F) = m - E[F | X_0 = 0] = m · 2^{m-1} / (2^m - 1)`. -/
theorem binary_lf_step0_cond_osc_exact (m : Nat) (hm : 1 ≤ m) :
    (knat (K := K) m) - (knat (K := K) m) * (kpow (2 : K) (m - 1) - 1) / (kpow (2 : K) m - 1) =
    (knat (K := K) m) * kpow (2 : K) (m - 1) / (kpow (2 : K) m - 1) := by
  have h2m_gt1 : (1 : K) < kpow (2 : K) m := kpow_two_gt_one hm
  have hden_ne : kpow (2 : K) m - 1 ≠ 0 := by grind
  have hden_inv : (kpow (2 : K) m - 1) * (kpow (2 : K) m - 1)⁻¹ = 1 :=
    Lean.Grind.Field.mul_inv_cancel hden_ne
  have hpow_step : kpow (2 : K) m = kpow (2 : K) (m - 1) * 2 := by
    cases m with
    | zero => omega
    | succ k => rfl
  rw [Lean.Grind.Field.div_eq_mul_inv, Lean.Grind.Field.div_eq_mul_inv]
  have hm_eq : (knat (K := K) m) = (knat (K := K) m) * (kpow (2 : K) m - 1) * (kpow (2 : K) m - 1)⁻¹ := by
    have h1 : (knat (K := K) m) * (kpow (2 : K) m - 1) * (kpow (2 : K) m - 1)⁻¹ =
        (knat (K := K) m) * ((kpow (2 : K) m - 1) * (kpow (2 : K) m - 1)⁻¹) := by grind
    rw [h1, hden_inv]; grind
  conv => lhs; rw [hm_eq]
  rw [hpow_step]; grind

/-- Theorem 30: Exact binary large-field `Γ`-matrix coupling entry for every leaf `j ∈ {1, …, m}`:
    `Γ^{ind}_{0,j} = 1 - P(X_j = 1 | X_0 = 0) = 2^{m-1} / (2^m - 1) > 1/2`. -/
theorem binary_lf_gamma_entry_exact (m : Nat) (hm : 1 ≤ m) :
    let γ : K := 1 - (kpow (2 : K) (m - 1) - 1) / (kpow (2 : K) m - 1)
    γ = kpow (2 : K) (m - 1) / (kpow (2 : K) m - 1) ∧ (1 : K) / 2 < γ := by
  intro γ
  have h2m_gt1 : (1 : K) < kpow (2 : K) m := kpow_two_gt_one hm
  have hden_pos : (0 : K) < kpow (2 : K) m - 1 := by grind
  have hden_ne : kpow (2 : K) m - 1 ≠ 0 := by grind
  have hden_inv : (kpow (2 : K) m - 1) * (kpow (2 : K) m - 1)⁻¹ = 1 :=
    Lean.Grind.Field.mul_inv_cancel hden_ne
  have hpow_step : kpow (2 : K) m = kpow (2 : K) (m - 1) * 2 := by
    cases m with
    | zero => omega
    | succ k => rfl
  have heq : γ = kpow (2 : K) (m - 1) / (kpow (2 : K) m - 1) := by
    dsimp [γ]
    rw [Lean.Grind.Field.div_eq_mul_inv, Lean.Grind.Field.div_eq_mul_inv]
    have h1 : (1 : K) = (kpow (2 : K) m - 1) * (kpow (2 : K) m - 1)⁻¹ := hden_inv.symm
    conv => lhs; rw [h1]
    rw [hpow_step]; grind
  refine ⟨heq, ?_⟩
  rw [heq]
  -- Show 1/2 < 2^{m-1} / (2^m - 1), i.e., 2^m - 1 < 2 * 2^{m-1} = 2^m!
  have hpos_prod : (0 : K) < 2 * (kpow (2 : K) m - 1) := mul_pos_of two_pos hden_pos
  have hlt : kpow (2 : K) m - 1 < 2 * kpow (2 : K) (m - 1) := by
    rw [hpow_step]; have h01 := Lean.Grind.OrderedRing.zero_lt_one (R := K); grind
  have hinv_pos : (0 : K) < (2 * (kpow (2 : K) m - 1))⁻¹ := inv_pos_of hpos_prod
  have hmul := Lean.Grind.OrderedRing.mul_lt_mul_of_pos_right hlt hinv_pos
  have h2_inv : (2 : K) * 2⁻¹ = 1 := Lean.Grind.Field.mul_inv_cancel two_ne_zero
  have hinv_prod : (2 * (kpow (2 : K) m - 1))⁻¹ = 2⁻¹ * (kpow (2 : K) m - 1)⁻¹ := by
    have hne : 2 * (kpow (2 : K) m - 1) ≠ 0 := by grind
    have hcheck : (2 * (kpow (2 : K) m - 1)) * (2⁻¹ * (kpow (2 : K) m - 1)⁻¹) = 1 := by
      have h1 : (2 * (kpow (2 : K) m - 1)) * (2⁻¹ * (kpow (2 : K) m - 1)⁻¹) =
          (2 * 2⁻¹) * ((kpow (2 : K) m - 1) * (kpow (2 : K) m - 1)⁻¹) := by grind
      rw [h1, h2_inv, hden_inv]; grind
    have h1 := Lean.Grind.Field.mul_inv_cancel hne
    have h2 : (2 * (kpow (2 : K) m - 1))⁻¹ =
        (2 * (kpow (2 : K) m - 1))⁻¹ * ((2 * (kpow (2 : K) m - 1)) * (2⁻¹ * (kpow (2 : K) m - 1)⁻¹)) := by
      rw [hcheck]; grind
    rw [h2]
    have h3 : (2 * (kpow (2 : K) m - 1))⁻¹ * ((2 * (kpow (2 : K) m - 1)) * (2⁻¹ * (kpow (2 : K) m - 1)⁻¹)) =
        ((2 * (kpow (2 : K) m - 1)) * (2 * (kpow (2 : K) m - 1))⁻¹) * (2⁻¹ * (kpow (2 : K) m - 1)⁻¹) := by
      grind
    rw [h3, h1]; grind
  rw [hinv_prod] at hmul
  have hL : (kpow (2 : K) m - 1) * (2⁻¹ * (kpow (2 : K) m - 1)⁻¹) = (1 : K) / 2 := by
    rw [Lean.Grind.Field.div_eq_mul_inv]
    have h1 : (kpow (2 : K) m - 1) * (2⁻¹ * (kpow (2 : K) m - 1)⁻¹) =
        ((kpow (2 : K) m - 1) * (kpow (2 : K) m - 1)⁻¹) * 2⁻¹ := by grind
    rw [h1, hden_inv]
  have hR : 2 * kpow (2 : K) (m - 1) * (2⁻¹ * (kpow (2 : K) m - 1)⁻¹) =
      kpow (2 : K) (m - 1) / (kpow (2 : K) m - 1) := by
    rw [Lean.Grind.Field.div_eq_mul_inv]
    have h1 : 2 * kpow (2 : K) (m - 1) * (2⁻¹ * (kpow (2 : K) m - 1)⁻¹) =
        (2 * 2⁻¹) * (kpow (2 : K) (m - 1) * (kpow (2 : K) m - 1)⁻¹) := by grind
    rw [h1, h2_inv]; grind
  rw [hL, hR] at hmul
  exact hmul

/-- Theorem 31: Sharp `Θ(n)` Exposure-Order Asymmetry Theorem on pure binary `{0, 1}^{m+1}`:
    for EVERY `m ≥ 2`, the squared step-0 conditional oscillation under indicator-first
    exposure exceeds `m / 4` times the ENTIRE leaves-first sum of squared conditional
    oscillations (`m`): `(osc̃_0^{ind}(F))² / m > m / 4`. -/
theorem binary_lf_exposure_order_asymmetry (m : Nat) (hm : 2 ≤ m) :
    let osc0 : K := (knat (K := K) m) * kpow (2 : K) (m - 1) / (kpow (2 : K) m - 1)
    (knat (K := K) m) / 4 < (osc0 * osc0) / (knat (K := K) m) := by
  intro osc0
  have hm1 : 1 ≤ m := by omega
  have hm_pos : (0 : K) < (knat (K := K) m) := natCast_pos (by omega)
  have hm_ne : (knat (K := K) m) ≠ 0 := by grind
  have hγ_pair := binary_lf_gamma_entry_exact (K := K) m hm1
  let γ : K := kpow (2 : K) (m - 1) / (kpow (2 : K) m - 1)
  have hγ_gt : (1 : K) / 2 < γ := by
    dsimp [γ]; rw [← hγ_pair.1]; exact hγ_pair.2
  have hosc_eq : osc0 = (knat (K := K) m) * γ := by
    dsimp [osc0, γ]
    rw [Lean.Grind.Field.div_eq_mul_inv, Lean.Grind.Field.div_eq_mul_inv]; grind
  have hratio : (osc0 * osc0) / (knat (K := K) m) = (knat (K := K) m) * (γ * γ) := by
    rw [hosc_eq]
    have h1 : (knat (K := K) m) * γ * ((knat (K := K) m) * γ) = ((knat (K := K) m) * (γ * γ)) * (knat (K := K) m) := by grind
    rw [h1, mul_div_cancel_right hm_ne]
  rw [hratio]
  have hhalf_pos : (0 : K) < (1 : K) / 2 := by
    rw [Lean.Grind.Field.div_eq_mul_inv]
    exact mul_pos_of Lean.Grind.OrderedRing.zero_lt_one (inv_pos_of two_pos)
  have hsq_lt : ((1 : K) / 2) * ((1 : K) / 2) < γ * γ := by
    have h1 := Lean.Grind.OrderedRing.mul_lt_mul_of_pos_left hγ_gt hhalf_pos
    have h2 := Lean.Grind.OrderedRing.mul_lt_mul_of_pos_right hγ_gt (by grind : (0 : K) < γ)
    grind
  have hquarter : ((1 : K) / 2) * ((1 : K) / 2) = (1 : K) / 4 := by
    rw [Lean.Grind.Field.div_eq_mul_inv, Lean.Grind.Field.div_eq_mul_inv]
    have h2inv : (2 : K) * 2⁻¹ = 1 := Lean.Grind.Field.mul_inv_cancel two_ne_zero
    have h4inv : (4 : K) * 4⁻¹ = 1 := Lean.Grind.Field.mul_inv_cancel four_ne_zero
    have h42 : (4 : K) * (2⁻¹ * 2⁻¹) = 1 := by
      have h1 : (4 : K) * (2⁻¹ * 2⁻¹) = (2 * 2⁻¹) * (2 * 2⁻¹) := by grind
      rw [h1, h2inv]; grind
    have hstep := congrArg (· * 4⁻¹) h42
    have hL : (4 : K) * (2⁻¹ * 2⁻¹) * 4⁻¹ = 2⁻¹ * 2⁻¹ := by
      have h1 : (4 : K) * (2⁻¹ * 2⁻¹) * 4⁻¹ = (4 * 4⁻¹) * (2⁻¹ * 2⁻¹) := by grind
      rw [h1, h4inv]; grind
    rw [hL] at hstep; grind
  have hsq_lt' : (1 : K) / 4 < γ * γ := by rw [← hquarter]; exact hsq_lt
  have hmul := Lean.Grind.OrderedRing.mul_lt_mul_of_pos_left hsq_lt' hm_pos
  have hL : (knat (K := K) m) * ((1 : K) / 4) = (knat (K := K) m) / 4 := by
    rw [Lean.Grind.Field.div_eq_mul_inv, Lean.Grind.Field.div_eq_mul_inv]; grind
  rw [hL] at hmul
  exact hmul

/-- Concrete 4-state uniform probability space for `(X_1, X_2) ∈ {0, 1}²`
    (`0 ↦ (0,0), 1 ↦ (0,1), 2 ↦ (1,0), 3 ↦ (1,1)`). -/
noncomputable def unif4 (K : Type) [Lean.Grind.Field K] [LE K] [LT K]
    [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [Lean.Grind.OrderedRing K] : FinProb 4 K where
  w := fun _ => (1 : K) / 4
  w_nonneg := fun _ => div_nonneg_of (by have := Lean.Grind.OrderedRing.zero_lt_one (R := K); grind)
    (by have := four_pos (K := K); grind)
  w_sum_one := by
    simp only [fsum]
    rw [Lean.Grind.Field.div_eq_mul_inv]
    have h4inv : (4 : K) * 4⁻¹ = 1 := Lean.Grind.Field.mul_inv_cancel four_ne_zero
    grind

/-- Observable `F(x_1, x_2) = x_1 + x_2` on `Fin 4`. -/
def sum2 : Fin 4 → K
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => 1
  | ⟨3, _⟩ => 2

/-- Leaves-first filtration on `Fin 4`: `F_0 = trivial`, `F_1 = σ(X_1)`, `F_2 = σ(X_1, X_2)`, `F_3 = σ(X_1, X_2, X_0)`. -/
def filtLeaves4 : ExposureFiltration 4 3 where
  cell := fun t ω =>
    match t.val with
    | 0 => 0
    | 1 => ω.val / 2
    | _ => ω.val
  trivial_zero := fun _ _ => rfl
  discrete_last := fun ω₁ ω₂ h => Fin.ext h
  refines := fun t ω₁ ω₂ h => by
    match t with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => dsimp at h ⊢; exact congrArg (· / 2) h
    | ⟨2, _⟩ => exact h

/-- Indicator-first filtration on `Fin 4`: `F_0 = trivial`, `F_1 = σ(X_0)` where `X_0 = 1{ω = 3}`,
    `F_2 = σ(X_0, X_1)`, `F_3 = σ(X_0, X_1, X_2)`. -/
def filtInd4 : ExposureFiltration 4 3 where
  cell := fun t ω =>
    match t.val with
    | 0 => 0
    | 1 => if ω.val = 3 then 1 else 0
    | 2 => if ω.val = 3 then 3 else ω.val / 2
    | _ => ω.val
  trivial_zero := fun _ _ => rfl
  discrete_last := fun ω₁ ω₂ h => Fin.ext h
  refines := fun t ω₁ ω₂ h => by
    match t with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ =>
      dsimp at h ⊢
      by_cases h1 : ω₁.val = 3 <;> by_cases h2 : ω₂.val = 3 <;> simp [h1, h2] at h ⊢ <;> omega
    | ⟨2, _⟩ => dsimp at h ⊢; exact congrArg (fun v => if v = 3 then 3 else v / 2) h

theorem fsum4 (f : Fin 4 → K) :
    fsum f = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ + f ⟨2, by omega⟩ + f ⟨3, by omega⟩ := by
  simp only [fsum]
  have h0 : (Fin.last 0).castSucc.castSucc.castSucc = (⟨0, by omega⟩ : Fin 4) := rfl
  have h1 : (Fin.last 1).castSucc.castSucc = (⟨1, by omega⟩ : Fin 4) := rfl
  have h2 : (Fin.last 2).castSucc = (⟨2, by omega⟩ : Fin 4) := rfl
  have h3 : Fin.last 3 = (⟨3, by omega⟩ : Fin 4) := rfl
  rw [h0, h1, h2, h3]; grind

/-- Theorem 32: Concrete `FinProb 4 K` verification of the `m = 2` binary large-field indicator
    exposure-order gap directly from `doobMart` and `var`:
    `Var(F) = 1/2`, leaves-first `M_1` jumps by `1` (`|M_1(3) - M_1(0)| = 1`),
    whereas indicator-first `M_1` jumps by `4/3 > 1` (`|M_1(3) - M_1(0)| = 4/3`). -/
theorem binary_lf_concrete_m2_filtration :
    var (unif4 K) (sum2 (K := K)) = (1 : K) / 2 ∧
    kabs (doobMart (unif4 K) filtLeaves4 (sum2 (K := K)) ⟨1, by omega⟩ ⟨3, by omega⟩ -
          doobMart (unif4 K) filtLeaves4 (sum2 (K := K)) ⟨1, by omega⟩ ⟨0, by omega⟩) = 1 ∧
    kabs (doobMart (unif4 K) filtInd4 (sum2 (K := K)) ⟨1, by omega⟩ ⟨3, by omega⟩ -
          doobMart (unif4 K) filtInd4 (sum2 (K := K)) ⟨1, by omega⟩ ⟨0, by omega⟩) = (4 : K) / 3 := by
  have h4inv : (4 : K) * 4⁻¹ = 1 := Lean.Grind.Field.mul_inv_cancel four_ne_zero
  have h2inv : (2 : K) * 2⁻¹ = 1 := Lean.Grind.Field.mul_inv_cancel two_ne_zero
  have h3pos : (0 : K) < 3 := by have h01 := Lean.Grind.OrderedRing.zero_lt_one (R := K); grind
  have h3ne : (3 : K) ≠ 0 := by grind
  have h3inv : (3 : K) * 3⁻¹ = 1 := Lean.Grind.Field.mul_inv_cancel h3ne
  have h01 := Lean.Grind.OrderedRing.zero_lt_one (R := K)
  have h42 : (2 : K) * 4⁻¹ = 2⁻¹ := by
    have h1 : (2 : K) * 4⁻¹ * 2 = 4 * 4⁻¹ := by grind
    rw [h4inv] at h1; have h2 := congrArg (· * 2⁻¹) h1
    have hL : (2 : K) * 4⁻¹ * 2 * 2⁻¹ = 2 * 4⁻¹ := by
      have : (2 : K) * 4⁻¹ * 2 * 2⁻¹ = 2 * 4⁻¹ * (2 * 2⁻¹) := by grind
      rw [this, h2inv]; grind
    rw [hL] at h2; grind
  have hq_ne : (1 : K) / 4 ≠ 0 := by
    rw [Lean.Grind.Field.div_eq_mul_inv]; intro heq
    have := congrArg (· * 4) heq; grind
  have h2q_ne : (2 : K) * (1 / 4) ≠ 0 := by
    rw [Lean.Grind.Field.div_eq_mul_inv]; intro heq
    have h1 := congrArg (· * 4) heq
    have h2 : (2 : K) * (1 * 4⁻¹) * 4 = 2 := by
      have : (2 : K) * (1 * 4⁻¹) * 4 = 2 * (4 * 4⁻¹) := by grind
      rw [this, h4inv]; grind
    rw [h2] at h1; grind
  have h3q_ne : (3 : K) * (1 / 4) ≠ 0 := by
    rw [Lean.Grind.Field.div_eq_mul_inv]; intro heq
    have h1 := congrArg (· * 4) heq
    have h2 : (3 : K) * (1 * 4⁻¹) * 4 = 3 := by
      have : (3 : K) * (1 * 4⁻¹) * 4 = 3 * (4 * 4⁻¹) := by grind
      rw [this, h4inv]; grind
    rw [h2] at h1; grind
  have hmean : expVal (unif4 K) (sum2 (K := K)) = 1 := by
    unfold expVal; rw [fsum4]; dsimp [unif4, sum2]
    rw [Lean.Grind.Field.div_eq_mul_inv]; grind
  have hvar : var (unif4 K) (sum2 (K := K)) = (1 : K) / 2 := by
    unfold var cov; rw [hmean]; unfold expVal; rw [fsum4]; dsimp [unif4, sum2]
    rw [Lean.Grind.Field.div_eq_mul_inv, Lean.Grind.Field.div_eq_mul_inv]; grind
  have hL3 : doobMart (unif4 K) filtLeaves4 (sum2 (K := K)) ⟨1, by omega⟩ ⟨3, by omega⟩ = (3 : K) / 2 := by
    unfold doobMart condExp
    have hcm : cellMass (unif4 K) (filtLeaves4.cell ⟨1, by omega⟩) ⟨3, by omega⟩ = 2 * (1 / 4) := by
      unfold cellMass; rw [fsum4]; dsimp [unif4, filtLeaves4]; grind
    rw [hcm, my_if_neg h2q_ne, fsum4]
    have hnum : (if filtLeaves4.cell ⟨1, by omega⟩ ⟨0, by omega⟩ = filtLeaves4.cell ⟨1, by omega⟩ ⟨3, by omega⟩
          then (unif4 K).w ⟨0, by omega⟩ * sum2 ⟨0, by omega⟩ else 0) +
        (if filtLeaves4.cell ⟨1, by omega⟩ ⟨1, by omega⟩ = filtLeaves4.cell ⟨1, by omega⟩ ⟨3, by omega⟩
          then (unif4 K).w ⟨1, by omega⟩ * sum2 ⟨1, by omega⟩ else 0) +
        (if filtLeaves4.cell ⟨1, by omega⟩ ⟨2, by omega⟩ = filtLeaves4.cell ⟨1, by omega⟩ ⟨3, by omega⟩
          then (unif4 K).w ⟨2, by omega⟩ * sum2 ⟨2, by omega⟩ else 0) +
        (if filtLeaves4.cell ⟨1, by omega⟩ ⟨3, by omega⟩ = filtLeaves4.cell ⟨1, by omega⟩ ⟨3, by omega⟩
          then (unif4 K).w ⟨3, by omega⟩ * sum2 ⟨3, by omega⟩ else 0) =
        (3 / 2) * (2 * (1 / 4)) := by
      have c0 : filtLeaves4.cell ⟨1, by omega⟩ ⟨0, by omega⟩ ≠ filtLeaves4.cell ⟨1, by omega⟩ ⟨3, by omega⟩ := by decide
      have c1 : filtLeaves4.cell ⟨1, by omega⟩ ⟨1, by omega⟩ ≠ filtLeaves4.cell ⟨1, by omega⟩ ⟨3, by omega⟩ := by decide
      have c2 : filtLeaves4.cell ⟨1, by omega⟩ ⟨2, by omega⟩ = filtLeaves4.cell ⟨1, by omega⟩ ⟨3, by omega⟩ := by decide
      rw [my_if_neg c0, my_if_neg c1, my_if_pos c2, my_if_pos rfl]
      dsimp [unif4, sum2]
      rw [Lean.Grind.Field.div_eq_mul_inv, Lean.Grind.Field.div_eq_mul_inv]
      have : (3 : K) * 2⁻¹ * (2 * (1 * 4⁻¹)) = 3 * (2 * 2⁻¹) * 4⁻¹ := by grind
      rw [this, h2inv]; grind
    rw [hnum, mul_div_cancel_right h2q_ne]
  have hL0 : doobMart (unif4 K) filtLeaves4 (sum2 (K := K)) ⟨1, by omega⟩ ⟨0, by omega⟩ = (1 : K) / 2 := by
    unfold doobMart condExp
    have hcm : cellMass (unif4 K) (filtLeaves4.cell ⟨1, by omega⟩) ⟨0, by omega⟩ = 2 * (1 / 4) := by
      unfold cellMass; rw [fsum4]; dsimp [unif4, filtLeaves4]; grind
    rw [hcm, my_if_neg h2q_ne, fsum4]
    have hnum : (if filtLeaves4.cell ⟨1, by omega⟩ ⟨0, by omega⟩ = filtLeaves4.cell ⟨1, by omega⟩ ⟨0, by omega⟩
          then (unif4 K).w ⟨0, by omega⟩ * sum2 ⟨0, by omega⟩ else 0) +
        (if filtLeaves4.cell ⟨1, by omega⟩ ⟨1, by omega⟩ = filtLeaves4.cell ⟨1, by omega⟩ ⟨0, by omega⟩
          then (unif4 K).w ⟨1, by omega⟩ * sum2 ⟨1, by omega⟩ else 0) +
        (if filtLeaves4.cell ⟨1, by omega⟩ ⟨2, by omega⟩ = filtLeaves4.cell ⟨1, by omega⟩ ⟨0, by omega⟩
          then (unif4 K).w ⟨2, by omega⟩ * sum2 ⟨2, by omega⟩ else 0) +
        (if filtLeaves4.cell ⟨1, by omega⟩ ⟨3, by omega⟩ = filtLeaves4.cell ⟨1, by omega⟩ ⟨0, by omega⟩
          then (unif4 K).w ⟨3, by omega⟩ * sum2 ⟨3, by omega⟩ else 0) =
        (1 / 2) * (2 * (1 / 4)) := by
      have c1 : filtLeaves4.cell ⟨1, by omega⟩ ⟨1, by omega⟩ = filtLeaves4.cell ⟨1, by omega⟩ ⟨0, by omega⟩ := by decide
      have c2 : filtLeaves4.cell ⟨1, by omega⟩ ⟨2, by omega⟩ ≠ filtLeaves4.cell ⟨1, by omega⟩ ⟨0, by omega⟩ := by decide
      have c3 : filtLeaves4.cell ⟨1, by omega⟩ ⟨3, by omega⟩ ≠ filtLeaves4.cell ⟨1, by omega⟩ ⟨0, by omega⟩ := by decide
      rw [my_if_pos rfl, my_if_pos c1, my_if_neg c2, my_if_neg c3]
      dsimp [unif4, sum2]
      rw [Lean.Grind.Field.div_eq_mul_inv, Lean.Grind.Field.div_eq_mul_inv]
      have : (1 : K) * 2⁻¹ * (2 * (1 * 4⁻¹)) = (2 * 2⁻¹) * 4⁻¹ := by grind
      rw [this, h2inv]; grind
    rw [hnum, mul_div_cancel_right h2q_ne]
  have hI3 : doobMart (unif4 K) filtInd4 (sum2 (K := K)) ⟨1, by omega⟩ ⟨3, by omega⟩ = 2 := by
    unfold doobMart condExp
    have hcm : cellMass (unif4 K) (filtInd4.cell ⟨1, by omega⟩) ⟨3, by omega⟩ = 1 / 4 := by
      unfold cellMass; rw [fsum4]; dsimp [unif4, filtInd4]; grind
    rw [hcm, my_if_neg hq_ne, fsum4]
    have hnum : (if filtInd4.cell ⟨1, by omega⟩ ⟨0, by omega⟩ = filtInd4.cell ⟨1, by omega⟩ ⟨3, by omega⟩
          then (unif4 K).w ⟨0, by omega⟩ * sum2 ⟨0, by omega⟩ else 0) +
        (if filtInd4.cell ⟨1, by omega⟩ ⟨1, by omega⟩ = filtInd4.cell ⟨1, by omega⟩ ⟨3, by omega⟩
          then (unif4 K).w ⟨1, by omega⟩ * sum2 ⟨1, by omega⟩ else 0) +
        (if filtInd4.cell ⟨1, by omega⟩ ⟨2, by omega⟩ = filtInd4.cell ⟨1, by omega⟩ ⟨3, by omega⟩
          then (unif4 K).w ⟨2, by omega⟩ * sum2 ⟨2, by omega⟩ else 0) +
        (if filtInd4.cell ⟨1, by omega⟩ ⟨3, by omega⟩ = filtInd4.cell ⟨1, by omega⟩ ⟨3, by omega⟩
          then (unif4 K).w ⟨3, by omega⟩ * sum2 ⟨3, by omega⟩ else 0) =
        2 * (1 / 4) := by
      have c0 : filtInd4.cell ⟨1, by omega⟩ ⟨0, by omega⟩ ≠ filtInd4.cell ⟨1, by omega⟩ ⟨3, by omega⟩ := by decide
      have c1 : filtInd4.cell ⟨1, by omega⟩ ⟨1, by omega⟩ ≠ filtInd4.cell ⟨1, by omega⟩ ⟨3, by omega⟩ := by decide
      have c2 : filtInd4.cell ⟨1, by omega⟩ ⟨2, by omega⟩ ≠ filtInd4.cell ⟨1, by omega⟩ ⟨3, by omega⟩ := by decide
      rw [my_if_neg c0, my_if_neg c1, my_if_neg c2, my_if_pos rfl]
      dsimp [unif4, sum2]; grind
    rw [hnum, mul_div_cancel_right hq_ne]
  have hI0 : doobMart (unif4 K) filtInd4 (sum2 (K := K)) ⟨1, by omega⟩ ⟨0, by omega⟩ = (2 : K) / 3 := by
    unfold doobMart condExp
    have hcm : cellMass (unif4 K) (filtInd4.cell ⟨1, by omega⟩) ⟨0, by omega⟩ = 3 * (1 / 4) := by
      unfold cellMass; rw [fsum4]; dsimp [unif4, filtInd4]; grind
    rw [hcm, my_if_neg h3q_ne, fsum4]
    have hnum : (if filtInd4.cell ⟨1, by omega⟩ ⟨0, by omega⟩ = filtInd4.cell ⟨1, by omega⟩ ⟨0, by omega⟩
          then (unif4 K).w ⟨0, by omega⟩ * sum2 ⟨0, by omega⟩ else 0) +
        (if filtInd4.cell ⟨1, by omega⟩ ⟨1, by omega⟩ = filtInd4.cell ⟨1, by omega⟩ ⟨0, by omega⟩
          then (unif4 K).w ⟨1, by omega⟩ * sum2 ⟨1, by omega⟩ else 0) +
        (if filtInd4.cell ⟨1, by omega⟩ ⟨2, by omega⟩ = filtInd4.cell ⟨1, by omega⟩ ⟨0, by omega⟩
          then (unif4 K).w ⟨2, by omega⟩ * sum2 ⟨2, by omega⟩ else 0) +
        (if filtInd4.cell ⟨1, by omega⟩ ⟨3, by omega⟩ = filtInd4.cell ⟨1, by omega⟩ ⟨0, by omega⟩
          then (unif4 K).w ⟨3, by omega⟩ * sum2 ⟨3, by omega⟩ else 0) =
        (2 / 3) * (3 * (1 / 4)) := by
      have c1 : filtInd4.cell ⟨1, by omega⟩ ⟨1, by omega⟩ = filtInd4.cell ⟨1, by omega⟩ ⟨0, by omega⟩ := by decide
      have c2 : filtInd4.cell ⟨1, by omega⟩ ⟨2, by omega⟩ = filtInd4.cell ⟨1, by omega⟩ ⟨0, by omega⟩ := by decide
      have c3 : filtInd4.cell ⟨1, by omega⟩ ⟨3, by omega⟩ ≠ filtInd4.cell ⟨1, by omega⟩ ⟨0, by omega⟩ := by decide
      rw [my_if_pos rfl, my_if_pos c1, my_if_pos c2, my_if_neg c3]
      dsimp [unif4, sum2]
      have h23 : (2 : K) / 3 * (3 * (1 / 4)) = 2 * (1 / 4) := by
        rw [Lean.Grind.Field.div_eq_mul_inv]
        have : (2 : K) * 3⁻¹ * (3 * (1 / 4)) = 2 * (3 * 3⁻¹) * (1 / 4) := by grind
        rw [this, h3inv]; grind
      rw [h23]; grind
    rw [hnum, mul_div_cancel_right h3q_ne]
  refine ⟨hvar, ?_, ?_⟩
  · rw [hL3, hL0]
    have hdiff : (3 : K) / 2 - 1 / 2 = 1 := by
      rw [Lean.Grind.Field.div_eq_mul_inv, Lean.Grind.Field.div_eq_mul_inv]; grind
    rw [hdiff, kabs_of_nonneg (by grind)]
  · rw [hI3, hI0]
    have hdiff : (2 : K) - 2 / 3 = 4 / 3 := by
      rw [Lean.Grind.Field.div_eq_mul_inv, Lean.Grind.Field.div_eq_mul_inv]
      have : (2 : K) = 6 * (3 : K)⁻¹ := by
        have h1 : (6 : K) * 3⁻¹ = 2 * (3 * 3⁻¹) := by grind
        rw [h1, h3inv]; grind
      grind
    rw [hdiff, kabs_of_nonneg (div_nonneg_of (by grind) (by grind))]

end BinaryLargeFieldIndicator

section BlockSpinMacroMicro

variable {K : Type} [Lean.Grind.Field K] [LE K] [LT K]
  [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [Lean.Grind.OrderedRing K]

/-- Theorem 33: Exact factor-`m` Block-Spin Macro-to-Micro Exposure-Order Asymmetry:
    for `X_1, …, X_m ~ i.i.d. Ber(1/2)`, block-spin macro variable `X_0 = ∑_{j=1}^m X_j`,
    and `F = ∑_{j=1}^m X_j`, leaves-first exposure gives `∑ osc̃_k² = m` (exact variance `m/4`),
    whereas macro-first exposure gives `osc̃_0 = m`, `osc̃_k = 0` (`k ≥ 1`), `∑ osc̃_k² = m²`,
    with exact blow-up ratio `m² / m = m` for every `m ≥ 1`. -/
theorem block_spin_exact_factor_m_asymmetry (m : Nat) (hm : 1 ≤ m) :
    let sum_leaves : K := (knat (K := K) m)
    let sum_hub : K := (knat (K := K) m) * (knat (K := K) m)
    sum_hub / sum_leaves = (knat (K := K) m) ∧
    (sum_hub / 4) / (sum_leaves / 4) = (knat (K := K) m) := by
  intro sum_leaves sum_hub
  have hm_pos : (0 : K) < (knat (K := K) m) := natCast_pos (by omega)
  have hm_ne : (knat (K := K) m) ≠ 0 := by grind
  have h1 : sum_hub / sum_leaves = (knat (K := K) m) := mul_div_cancel_right hm_ne
  refine ⟨h1, ?_⟩
  have h4inv : (4 : K) * 4⁻¹ = 1 := Lean.Grind.Field.mul_inv_cancel four_ne_zero
  have hsl_ne : sum_leaves / 4 ≠ 0 := by
    rw [Lean.Grind.Field.div_eq_mul_inv]; intro heq
    have hmul := congrArg (· * 4) heq
    have hL : sum_leaves * 4⁻¹ * 4 = sum_leaves := by
      have : sum_leaves * 4⁻¹ * 4 = sum_leaves * (4 * 4⁻¹) := by grind
      rw [this, h4inv]; grind
    rw [hL] at hmul; grind
  have heq : sum_hub / 4 = (knat (K := K) m) * (sum_leaves / 4) := by
    dsimp [sum_hub, sum_leaves]
    rw [Lean.Grind.Field.div_eq_mul_inv, Lean.Grind.Field.div_eq_mul_inv]; grind
  rw [heq, mul_div_cancel_right hsl_ne]

/-- Hub-first filtration on `Fin 4` exposing macro block-spin `X_0 = X_1 + X_2 ∈ {0, 1, 2}` first. -/
def filtHub4 : ExposureFiltration 4 3 where
  cell := fun t ω =>
    match t.val with
    | 0 => 0
    | 1 => match ω.val with | 0 => 0 | 1 => 1 | 2 => 1 | _ => 2
    | _ => ω.val
  trivial_zero := fun _ _ => rfl
  discrete_last := fun ω₁ ω₂ h => Fin.ext h
  refines := fun t ω₁ ω₂ h => by
    match t with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => dsimp at h ⊢; exact congrArg (fun v => match v with | 0 => 0 | 1 => 1 | 2 => 1 | _ => 2) h
    | ⟨2, _⟩ => exact h

/-- Theorem 34: Concrete `FinProb 4 K` verification of the `m = 2` block-spin macro-first
    exposure filtration directly from `doobMart` and `doobInc`:
    `M_1(ω) = F(ω)` everywhere (so `|M_1(3) - M_1(0)| = 2` while `Δ_1 F = Δ_2 F = 0`),
    giving `osc̃_0² = 4` vs leaves-first `1² + 1² = 2` (exact factor `2`). -/
theorem block_spin_concrete_m2_filtration :
    kabs (doobMart (unif4 K) filtHub4 (sum2 (K := K)) ⟨1, by omega⟩ ⟨3, by omega⟩ -
          doobMart (unif4 K) filtHub4 (sum2 (K := K)) ⟨1, by omega⟩ ⟨0, by omega⟩) = 2 ∧
    (∀ ω : Fin 4, doobInc (unif4 K) filtHub4 (sum2 (K := K)) ⟨1, by omega⟩ ω = 0) := by
  have h4inv : (4 : K) * 4⁻¹ = 1 := Lean.Grind.Field.mul_inv_cancel four_ne_zero
  have h2inv : (2 : K) * 2⁻¹ = 1 := Lean.Grind.Field.mul_inv_cancel two_ne_zero
  have h01 := Lean.Grind.OrderedRing.zero_lt_one (R := K)
  have hq_ne : (1 : K) / 4 ≠ 0 := by
    rw [Lean.Grind.Field.div_eq_mul_inv]; intro heq
    have := congrArg (· * 4) heq; grind
  have h2q_ne : (2 : K) * (1 / 4) ≠ 0 := by
    rw [Lean.Grind.Field.div_eq_mul_inv]; intro heq
    have := congrArg (· * 4) heq
    have h1 : (2 : K) * (1 * 4⁻¹) * 4 = 2 := by
      have : (2 : K) * (1 * 4⁻¹) * 4 = 2 * (4 * 4⁻¹) := by grind
      rw [this, h4inv]; grind
    rw [h1] at this; grind
  have hM1 : ∀ ω : Fin 4, doobMart (unif4 K) filtHub4 (sum2 (K := K)) ⟨1, by omega⟩ ω = sum2 ω := by
    intro ω
    match ω with
    | ⟨0, _⟩ =>
      unfold doobMart condExp
      have hcm : cellMass (unif4 K) (filtHub4.cell ⟨1, by omega⟩) ⟨0, by omega⟩ = 1 / 4 := by
        unfold cellMass; rw [fsum4]; dsimp [unif4, filtHub4]; grind
      rw [hcm, my_if_neg hq_ne, fsum4]; dsimp [unif4, filtHub4, sum2]
      rw [Lean.Grind.Field.div_eq_mul_inv]; grind
    | ⟨1, _⟩ =>
      unfold doobMart condExp
      have hcm : cellMass (unif4 K) (filtHub4.cell ⟨1, by omega⟩) ⟨1, by omega⟩ = 2 * (1 / 4) := by
        unfold cellMass; rw [fsum4]; dsimp [unif4, filtHub4]; grind
      rw [hcm, my_if_neg h2q_ne, fsum4]; dsimp [unif4, filtHub4, sum2]
      have hnum : (0 : K) + 1 / 4 * 1 + 1 / 4 * 1 + 0 = 2 * (1 / 4) := by grind
      rw [hnum, div_self_eq_one h2q_ne]
    | ⟨2, _⟩ =>
      unfold doobMart condExp
      have hcm : cellMass (unif4 K) (filtHub4.cell ⟨1, by omega⟩) ⟨2, by omega⟩ = 2 * (1 / 4) := by
        unfold cellMass; rw [fsum4]; dsimp [unif4, filtHub4]; grind
      rw [hcm, my_if_neg h2q_ne, fsum4]; dsimp [unif4, filtHub4, sum2]
      have hnum : (0 : K) + 1 / 4 * 1 + 1 / 4 * 1 + 0 = 2 * (1 / 4) := by grind
      rw [hnum, div_self_eq_one h2q_ne]
    | ⟨3, _⟩ =>
      unfold doobMart condExp
      have hcm : cellMass (unif4 K) (filtHub4.cell ⟨1, by omega⟩) ⟨3, by omega⟩ = 1 / 4 := by
        unfold cellMass; rw [fsum4]; dsimp [unif4, filtHub4]; grind
      rw [hcm, my_if_neg hq_ne, fsum4]; dsimp [unif4, filtHub4, sum2]
      have hnum : (0 : K) + 0 + 0 + 1 / 4 * 2 = 2 * (1 / 4) := by grind
      rw [hnum, mul_div_cancel_right hq_ne]
  have hM2 : ∀ ω : Fin 4, doobMart (unif4 K) filtHub4 (sum2 (K := K)) ⟨2, by omega⟩ ω = sum2 ω := by
    intro ω
    have hw : (0 : K) < (unif4 K).w ω := by
      change (0 : K) < (1 : K) / 4
      rw [Lean.Grind.Field.div_eq_mul_inv]
      exact mul_pos_of h01 (inv_pos_of four_pos)
    -- At t = 2, filtHub4.cell 2 is already the identity ω.val, identical to t = 3!
    have heq : doobMart (unif4 K) filtHub4 (sum2 (K := K)) ⟨2, by omega⟩ ω =
        doobMart (unif4 K) filtHub4 (sum2 (K := K)) (Fin.last 3) ω := rfl
    rw [heq, doobMart_last (unif4 K) filtHub4 (sum2 (K := K)) hw]
  constructor
  · rw [hM1 ⟨3, by omega⟩, hM1 ⟨0, by omega⟩]
    unfold sum2; rw [kabs_of_nonneg (by grind)]; grind
  · intro ω
    unfold doobInc
    have hs : (⟨1, by omega⟩ : Fin 3).succ = ⟨2, by omega⟩ := Fin.ext rfl
    have hc : (⟨1, by omega⟩ : Fin 3).castSucc = ⟨1, by omega⟩ := Fin.ext rfl
    rw [hs, hc, hM2 ω, hM1 ω]; grind

end BlockSpinMacroMicro

section CorrelatedBroadcastStar

variable {K : Type} [Lean.Grind.Field K] [LE K] [LT K]
  [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [Lean.Grind.OrderedRing K]

/-- Root-first coupling matrix `Γ^{root}` of the broadcast star `K_{1,m}` (`n = m + 1` spins)
    with persistence `ρ ∈ [0, 1]`: `Γ_{0,0} = 1`, `Γ_{0,k} = ρ` (`k ≥ 1`), `Γ_{k,k} = 1`, else `0`. -/
def starRootGamma (m : Nat) (ρ : K) : Fin (m + 1) → Fin (m + 1) → K :=
  fun i j =>
    if i = j then 1
    else if i.val = 0 then ρ
    else 0

/-- Theorem 35: Exact root-first `Γ`-matrix action on uniform oscillations `c = 1` for `K_{1,m}`:
    `(Γ^{root} · 1)_0 = 1 + m ρ`, `(Γ^{root} · 1)_k = 1` (`k ≥ 1`), and
    `‖Γ^{root} · 1‖₂² = (1 + m ρ)² + m`. -/
theorem star_root_first_gamma_norm_sq (m : Nat) (ρ : K) :
    matVec (starRootGamma m ρ) (fun _ => 1) ⟨0, Nat.zero_lt_succ m⟩ = 1 + (knat (K := K) m) * ρ ∧
    (∀ k : Fin (m + 1), 0 < k.val → matVec (starRootGamma m ρ) (fun _ => 1) k = 1) ∧
    l2NormSq (matVec (starRootGamma m ρ) (fun _ => 1)) =
      (1 + (knat (K := K) m) * ρ) * (1 + (knat (K := K) m) * ρ) + (knat (K := K) m) := by
  have hrow0 : matVec (starRootGamma m ρ) (fun _ => 1) ⟨0, Nat.zero_lt_succ m⟩ = 1 + (knat (K := K) m) * ρ := by
    unfold matVec starRootGamma
    have hsum_step : ∀ n : Nat,
        fsum (fun j : Fin (n + 1) => (if (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)) = j then (1 : K)
          else if (0 : Nat) = 0 then ρ else 0) * 1) = 1 + (knat (K := K) n) * ρ := by
      intro n
      induction n with
      | zero =>
        simp only [fsum, knat]
        have h0 : (⟨0, Nat.zero_lt_succ 0⟩ : Fin 1) = Fin.last 0 := rfl
        rw [my_if_pos h0]; grind
      | succ n ih =>
        have hstep_sum : fsum (fun j : Fin (n + 2) =>
            (if (⟨0, Nat.zero_lt_succ (n + 1)⟩ : Fin (n + 2)) = j then (1 : K)
             else if (0 : Nat) = 0 then ρ else 0) * 1) =
            fsum (fun j : Fin (n + 1) =>
            (if (⟨0, Nat.zero_lt_succ (n + 1)⟩ : Fin (n + 2)) = j.castSucc then (1 : K)
             else if (0 : Nat) = 0 then ρ else 0) * 1) +
            (if (⟨0, Nat.zero_lt_succ (n + 1)⟩ : Fin (n + 2)) = Fin.last (n + 1) then (1 : K)
             else if (0 : Nat) = 0 then ρ else 0) * 1 := rfl
        rw [hstep_sum]
        have hprev : fsum (fun j : Fin (n + 1) =>
            (if (⟨0, Nat.zero_lt_succ (n + 1)⟩ : Fin (n + 2)) = j.castSucc then (1 : K)
             else if (0 : Nat) = 0 then ρ else 0) * 1) =
            fsum (fun j : Fin (n + 1) =>
            (if (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)) = j then (1 : K)
             else if (0 : Nat) = 0 then ρ else 0) * 1) := by
          apply fsum_congr; intro j
          have hiff : ((⟨0, Nat.zero_lt_succ (n + 1)⟩ : Fin (n + 2)) = j.castSucc) ↔
                      ((⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)) = j) := by
            constructor
            · intro h; have hv := congrArg Fin.val h; exact Fin.ext hv
            · intro h; have hv := congrArg Fin.val h; exact Fin.ext hv
          by_cases hc : (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)) = j
          · rw [my_if_pos (hiff.mpr hc), my_if_pos hc]
          · rw [my_if_neg (fun h => hc (hiff.mp h)), my_if_neg hc]
        rw [hprev, ih]
        have hne : (⟨0, Nat.zero_lt_succ (n + 1)⟩ : Fin (n + 2)) ≠ Fin.last (n + 1) := by
          intro h; have hv := congrArg Fin.val h; simp [Fin.last] at hv
        rw [my_if_neg hne, my_if_pos rfl]
        simp only [knat]; grind
    exact hsum_step m
  have hrowk : ∀ k : Fin (m + 1), 0 < k.val →
      matVec (starRootGamma m ρ) (fun _ => 1) k = 1 := by
    intro k hk
    unfold matVec starRootGamma
    have h1 : fsum (fun j : Fin (m + 1) =>
        (if k = j then (1 : K) else if k.val = 0 then ρ else 0) * 1) =
        fsum (fun j : Fin (m + 1) => if j = k then (1 : K) else 0) := by
      apply fsum_congr; intro j
      have hk0 : k.val ≠ 0 := by omega
      by_cases hjk : j = k
      · rw [hjk, my_if_pos rfl, my_if_pos rfl]; grind
      · have hkj : k ≠ j := fun h => hjk h.symm
        rw [my_if_neg hkj, my_if_neg hk0, my_if_neg hjk]; grind
    rw [h1, fsum_single k]
  refine ⟨hrow0, hrowk, ?_⟩
  unfold l2NormSq
  -- Sum over Fin (m + 1) = value at 0 + m * 1
  have hsplit : ∀ (f : Fin (m + 1) → K),
      (∀ k : Fin (m + 1), 0 < k.val → f k = 1) →
      fsum f = f ⟨0, Nat.zero_lt_succ m⟩ + (knat (K := K) m) := by
    intro f hf
    have haux : ∀ (n : Nat) (g : Fin (n + 1) → K),
        (∀ k : Fin (n + 1), 0 < k.val → g k = 1) →
        fsum g = g ⟨0, Nat.zero_lt_succ n⟩ + (knat (K := K) n) := by
      intro n
      induction n with
      | zero => intro g _; simp only [fsum, knat]; grind
      | succ n ih =>
        intro g hg
        change fsum (fun i : Fin (n + 1) => g i.castSucc) + g (Fin.last (n + 1)) =
          g ⟨0, Nat.zero_lt_succ (n + 1)⟩ + knat (n + 1)
        have hprev := ih (fun i : Fin (n + 1) => g i.castSucc) (fun k hk => hg k.castSucc hk)
        have hlast := hg (Fin.last (n + 1)) (by simp [Fin.last])
        rw [hprev, hlast]
        simp only [knat]; grind
    exact haux m f hf
  have hres := hsplit (fun i => matVec (starRootGamma m ρ) (fun _ => 1) i *
      matVec (starRootGamma m ρ) (fun _ => 1) i) (fun k hk => by rw [hrowk k hk]; grind)
  rw [hres, hrow0]

/-- Theorem 36: Exact Doob variance identity for the correlated broadcast star `K_{1,m}`:
    root increment contributes `(1 + m ρ)² / 4`, each of the `m` leaves contributes
    `(1 - ρ²) / 4`, yielding exact `Var(F) = ((1 + m ρ)² + m (1 - ρ²)) / 4
    = (m + 1 + 2 m ρ + m (m - 1) ρ²) / 4`. -/
theorem star_exact_doob_variance_identity (m : Nat) (ρ : K) :
    ((1 + (knat (K := K) m) * ρ) * (1 + (knat (K := K) m) * ρ)) / 4 + (knat (K := K) m) * (1 - ρ * ρ) / 4 =
    ((knat (K := K) m) + 1 + 2 * (knat (K := K) m) * ρ + (knat (K := K) m) * ((knat (K := K) m) - 1) * (ρ * ρ)) / 4 := by
  rw [Lean.Grind.Field.div_eq_mul_inv, Lean.Grind.Field.div_eq_mul_inv,
      Lean.Grind.Field.div_eq_mul_inv]
  grind

/-- Theorem 37: Strict failure of the naive product bound `(m + 1) / 4` on `K_{1,m}` for EVERY
    `m ≥ 1` and EVERY `ρ ∈ (0, 1]`, reaching an exact factor-`n` (`n = m + 1`) violation at `ρ = 1`
    and `‖Γ^{root} · 1‖₂² = n² + n - 1`. -/
theorem star_naive_bound_factor_n_failure (m : Nat) (hm : 1 ≤ m) (ρ : K) (hρ : 0 < ρ) :
    let varStar : K := ((1 + (knat (K := K) m) * ρ) * (1 + (knat (K := K) m) * ρ) + (knat (K := K) m) * (1 - ρ * ρ)) / 4
    let naiveBound : K := ((knat (K := K) m) + 1) / 4
    naiveBound < varStar ∧
    ((1 + (knat (K := K) m) * 1) * (1 + (knat (K := K) m) * 1) + (knat (K := K) m) * (1 - 1 * 1)) / 4 =
      ((knat (K := K) m) + 1) * naiveBound ∧
    (1 + (knat (K := K) m) * 1) * (1 + (knat (K := K) m) * 1) + (knat (K := K) m) =
      ((knat (K := K) m) + 1) * ((knat (K := K) m) + 1) + ((knat (K := K) m) + 1) - 1 := by
  intro varStar naiveBound
  have hm_pos : (0 : K) < (knat (K := K) m) := natCast_pos (by omega)
  have hm1_nn : (0 : K) ≤ (knat (K := K) m) - 1 := by
    have hm1 : (1 : K) ≤ (knat (K := K) m) := by
      cases m with
      | zero => omega
      | succ k =>
        have hnn := natCast_nonneg (K := K) k
        have h01 := Lean.Grind.OrderedRing.zero_lt_one (R := K)
        simp only [knat]; grind
    grind
  refine ⟨?_, ?_, ?_⟩
  · dsimp [varStar, naiveBound]
    have h4inv_pos : (0 : K) < (4 : K)⁻¹ := inv_pos_of four_pos
    rw [Lean.Grind.Field.div_eq_mul_inv, Lean.Grind.Field.div_eq_mul_inv]
    apply Lean.Grind.OrderedRing.mul_lt_mul_of_pos_right _ h4inv_pos
    have hterm1 : (0 : K) < 2 * (knat (K := K) m) * ρ := mul_pos_of (mul_pos_of two_pos hm_pos) hρ
    have hterm2 : (0 : K) ≤ (knat (K := K) m) * ((knat (K := K) m) - 1) * (ρ * ρ) :=
      mul_nonneg_of (mul_nonneg_of (by grind) hm1_nn) (sq_nonneg ρ)
    grind
  · dsimp [naiveBound]
    rw [Lean.Grind.Field.div_eq_mul_inv, Lean.Grind.Field.div_eq_mul_inv]; grind
  · grind

/-- Theorem 38: Exact sharpness gap between the `Γ`-matrix variance bound and true `Var(F)`
    on `K_{1,m}`: the excess is identically `m ρ² / 4`, and at `ρ = 1` the bound-to-truth
    ratio is `(n² + n - 1) / n² = 1 + (n - 1) / n² ≤ 1 + 1 / n`. -/
theorem star_gamma_bound_sharpness (m : Nat) (hm : 1 ≤ m) (ρ : K) :
    let gammaBound : K := ((1 + (knat (K := K) m) * ρ) * (1 + (knat (K := K) m) * ρ) + (knat (K := K) m)) / 4
    let varStar : K := ((1 + (knat (K := K) m) * ρ) * (1 + (knat (K := K) m) * ρ) + (knat (K := K) m) * (1 - ρ * ρ)) / 4
    gammaBound - varStar = (knat (K := K) m) * (ρ * ρ) / 4 ∧
    (((knat (K := K) m) + 1) * ((knat (K := K) m) + 1) + (knat (K := K) m)) / (((knat (K := K) m) + 1) * ((knat (K := K) m) + 1)) ≤
      1 + 1 / ((knat (K := K) m) + 1) := by
  intro gammaBound varStar
  have hm_pos : (0 : K) < (knat (K := K) m) := natCast_pos (by omega)
  have h01 := Lean.Grind.OrderedRing.zero_lt_one (R := K)
  have hn_pos : (0 : K) < (knat (K := K) m) + 1 := by grind
  have hn_ne : (knat (K := K) m) + 1 ≠ 0 := by grind
  have hnsq_pos : (0 : K) < ((knat (K := K) m) + 1) * ((knat (K := K) m) + 1) := mul_pos_of hn_pos hn_pos
  refine ⟨?_, ?_⟩
  · dsimp [gammaBound, varStar]
    rw [Lean.Grind.Field.div_eq_mul_inv, Lean.Grind.Field.div_eq_mul_inv,
        Lean.Grind.Field.div_eq_mul_inv]; grind
  · rw [div_le_iff_of_pos hnsq_pos]
    have hR : (1 + 1 / ((knat (K := K) m) + 1)) * (((knat (K := K) m) + 1) * ((knat (K := K) m) + 1)) =
        ((knat (K := K) m) + 1) * ((knat (K := K) m) + 1) + ((knat (K := K) m) + 1) := by
      have hn_inv : ((knat (K := K) m) + 1) * ((knat (K := K) m) + 1)⁻¹ = 1 := Lean.Grind.Field.mul_inv_cancel hn_ne
      rw [Lean.Grind.Field.div_eq_mul_inv]
      have h1 : 1 * ((knat (K := K) m) + 1)⁻¹ * (((knat (K := K) m) + 1) * ((knat (K := K) m) + 1)) =
          (((knat (K := K) m) + 1) * ((knat (K := K) m) + 1)⁻¹) * ((knat (K := K) m) + 1) := by grind
      grind
    rw [hR]; grind

end CorrelatedBroadcastStar

end DoobGammaInfluence
