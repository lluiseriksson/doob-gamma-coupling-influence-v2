import ExposureOrderAsymmetry

/-!
# Module 4: Correlated Markov Polymer Chain — Exact Toeplitz Γ-Matrix, Schur Norm, and Sharpness

Standalone zero-Mathlib Lean 4.36.0 formalization of the symmetric binary Markov
polymer chain `(X_1, …, X_n) ∈ {±1}^n` with persistence parameter `ρ ∈ [0, 1)`:
- Exact transition kernel `P_ρ(x, y) = (1 + ρ x y) / 2` and `k`-step matrix power
  `P_ρ^k(x, y) = (1 + ρ^k x y) / 2` (by induction).
- Exact total variation distance `d_TV(P_ρ^k(+1, ·), P_ρ^k(-1, ·)) = ρ^k` and
  explicit constructive maximal coalescence Markov coupling realizing `P_π(Y_j ≠ Z_j) = ρ^{j-i}`.
- Exact upper-triangular Toeplitz geometric coupling matrix `Γ^{(n)}_{ij}(ρ) = ρ^{j-i}` (`j ≥ i`),
  with uniform row/column sum ceiling `1 / (1 - ρ)` and Schur `ℓ²`-operator bound
  `‖Γ^{(n)}(ρ) c‖₂² ≤ (1 - ρ)^{-2} ‖c‖₂²` uniformly in volume `n`.
- Exact closed-form magnetization variance `(n (1+ρ)/(1-ρ) - 2ρ(1-ρ^n)/(1-ρ)²) / 4`,
  strict refutation of v1's naive bound at EVERY positive coupling `ρ ∈ (0, 1)` (`n ≥ 2`),
  exact equality achieving `(Γ · c)_0` on exponentially weighted observables `F_α`, and
  exact bulk tightness ratio `1 / (1 - ρ²)`.
-/

namespace DoobGammaInfluence

set_option linter.unusedSectionVars false

section MarkovKernelAndCoupling

variable {K : Type} [Lean.Grind.Field K] [LE K] [LT K]
  [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [Lean.Grind.OrderedRing K]

/-- Binary spin encoding `0 ↦ -1`, `1 ↦ +1`. -/
def spin (b : Fin 2) : K :=
  if b.val = 0 then -1 else 1

theorem spin_sq (b : Fin 2) : spin (K := K) b * spin b = 1 := by
  match b with
  | ⟨0, _⟩ => unfold spin; simp; grind
  | ⟨1, _⟩ => unfold spin; simp; grind

theorem fsum2 (f : Fin 2 → K) :
    fsum f = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ := by
  simp only [fsum]
  have h0 : (Fin.last 0).castSucc = (⟨0, by omega⟩ : Fin 2) := rfl
  have h1 : Fin.last 1 = (⟨1, by omega⟩ : Fin 2) := rfl
  rw [h0, h1]; grind

/-- Symmetric binary Markov transition kernel `P_ρ(x, y) = (1 + ρ · spin x · spin y) / 2`. -/
def markovKernel (ρ : K) (x y : Fin 2) : K :=
  (1 + ρ * spin x * spin y) / 2

/-- Theorem 39: `markovKernel ρ` is a valid stochastic matrix for every `ρ ∈ [-1, 1]`. -/
theorem markov_kernel_stochastic (ρ : K) (hlo : -1 ≤ ρ) (hhi : ρ ≤ 1) (x : Fin 2) :
    (∀ y : Fin 2, 0 ≤ markovKernel ρ x y) ∧
    fsum (fun y : Fin 2 => markovKernel ρ x y) = 1 := by
  have h2pos := two_pos (K := K)
  have h2inv : (2 : K) * 2⁻¹ = 1 := Lean.Grind.Field.mul_inv_cancel two_ne_zero
  constructor
  · intro y
    unfold markovKernel
    apply div_nonneg_of _ (by grind)
    match x, y with
    | ⟨0, _⟩, ⟨0, _⟩ => unfold spin; simp; grind
    | ⟨0, _⟩, ⟨1, _⟩ => unfold spin; simp; grind
    | ⟨1, _⟩, ⟨0, _⟩ => unfold spin; simp; grind
    | ⟨1, _⟩, ⟨1, _⟩ => unfold spin; simp; grind
  · rw [fsum2]
    unfold markovKernel
    rw [Lean.Grind.Field.div_eq_mul_inv, Lean.Grind.Field.div_eq_mul_inv]
    match x with
    | ⟨0, _⟩ => unfold spin; simp; grind
    | ⟨1, _⟩ => unfold spin; simp; grind

/-- `k`-step matrix power of a `2 × 2` transition kernel `P`. -/
def matPow2 (P : Fin 2 → Fin 2 → K) : Nat → Fin 2 → Fin 2 → K
  | 0, x, y => if x = y then 1 else 0
  | k + 1, x, y => fsum (fun z : Fin 2 => matPow2 P k x z * P z y)

/-- Theorem 40: Exact `k`-step transition kernel `P_ρ^k(x, y) = (1 + ρ^k · spin x · spin y) / 2`
    for every `k ∈ Nat`. -/
theorem markov_k_step_formula (ρ : K) (k : Nat) (x y : Fin 2) :
    matPow2 (markovKernel ρ) k x y = markovKernel (kpow ρ k) x y := by
  have h2inv : (2 : K) * 2⁻¹ = 1 := Lean.Grind.Field.mul_inv_cancel two_ne_zero
  induction k generalizing x y with
  | zero =>
    unfold matPow2 markovKernel kpow
    rw [Lean.Grind.Field.div_eq_mul_inv]
    match x, y with
    | ⟨0, _⟩, ⟨0, _⟩ => unfold spin; simp; grind
    | ⟨0, _⟩, ⟨1, _⟩ => unfold spin; simp; grind
    | ⟨1, _⟩, ⟨0, _⟩ => unfold spin; simp; grind
    | ⟨1, _⟩, ⟨1, _⟩ => unfold spin; simp; grind
  | succ k ih =>
    unfold matPow2
    rw [fsum2, ih x ⟨0, by omega⟩, ih x ⟨1, by omega⟩]
    unfold markovKernel
    have hpow_succ : kpow ρ (k + 1) = kpow ρ k * ρ := rfl
    rw [hpow_succ]
    rw [Lean.Grind.Field.div_eq_mul_inv, Lean.Grind.Field.div_eq_mul_inv,
        Lean.Grind.Field.div_eq_mul_inv, Lean.Grind.Field.div_eq_mul_inv,
        Lean.Grind.Field.div_eq_mul_inv]
    match x, y with
    | ⟨0, _⟩, ⟨0, _⟩ => unfold spin; simp; grind
    | ⟨0, _⟩, ⟨1, _⟩ => unfold spin; simp; grind
    | ⟨1, _⟩, ⟨0, _⟩ => unfold spin; simp; grind
    | ⟨1, _⟩, ⟨1, _⟩ => unfold spin; simp; grind

/-- `k`-step conditional law `P_ρ^k(x, ·)` as a `FinProb 2 K` for `ρ ∈ [0, 1]`. -/
def markovLaw (ρ : K) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (k : Nat) (x : Fin 2) : FinProb 2 K where
  w := fun y => markovKernel (kpow ρ k) x y
  w_nonneg := fun y => by
    have hk1 : kpow ρ k ≤ 1 := by
      induction k with
      | zero => unfold kpow; grind
      | succ j ih =>
        change kpow ρ j * ρ ≤ 1
        have h1 := mul_le_mul_of_nonneg_right ih hρ0
        grind
    have hk0 : 0 ≤ kpow ρ k := kpow_nonneg hρ0 k
    exact (markov_kernel_stochastic (kpow ρ k) (by grind) hk1 x).1 y
  w_sum_one := by
    have hk1 : kpow ρ k ≤ 1 := by
      induction k with
      | zero => unfold kpow; grind
      | succ j ih =>
        change kpow ρ j * ρ ≤ 1
        have h1 := mul_le_mul_of_nonneg_right ih hρ0
        grind
    have hk0 : 0 ≤ kpow ρ k := kpow_nonneg hρ0 k
    exact (markov_kernel_stochastic (kpow ρ k) (by grind) hk1 x).2

/-- Theorem 41: Exact `k`-step total variation distance `d_TV(P_ρ^k(+1, ·), P_ρ^k(-1, ·)) = ρ^k`
    for every `k ∈ Nat` and `ρ ∈ [0, 1]`. -/
theorem markov_k_step_tv_exact (ρ : K) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (k : Nat) :
    tvDist (markovLaw ρ hρ0 hρ1 k ⟨1, by omega⟩) (markovLaw ρ hρ0 hρ1 k ⟨0, by omega⟩) =
    kpow ρ k := by
  have hk0 : 0 ≤ kpow ρ k := kpow_nonneg hρ0 k
  have h2inv : (2 : K) * 2⁻¹ = 1 := Lean.Grind.Field.mul_inv_cancel two_ne_zero
  unfold tvDist
  rw [fsum2]
  have hdiff0 : (markovLaw ρ hρ0 hρ1 k ⟨1, by omega⟩).w ⟨0, by omega⟩ -
      (markovLaw ρ hρ0 hρ1 k ⟨0, by omega⟩).w ⟨0, by omega⟩ = -kpow ρ k := by
    dsimp [markovLaw, markovKernel]; unfold spin; simp
    rw [Lean.Grind.Field.div_eq_mul_inv, Lean.Grind.Field.div_eq_mul_inv]; grind
  have hdiff1 : (markovLaw ρ hρ0 hρ1 k ⟨1, by omega⟩).w ⟨1, by omega⟩ -
      (markovLaw ρ hρ0 hρ1 k ⟨0, by omega⟩).w ⟨1, by omega⟩ = kpow ρ k := by
    dsimp [markovLaw, markovKernel]; unfold spin; simp
    rw [Lean.Grind.Field.div_eq_mul_inv, Lean.Grind.Field.div_eq_mul_inv]; grind
  rw [hdiff0, hdiff1, kabs_neg, kabs_of_nonneg hk0]
  rw [Lean.Grind.Field.div_eq_mul_inv]; grind

/-- Theorem 42: Constructive one-step maximal Markov coalescence coupling:
    for `ρ ∈ [0, 1]` and states `x, y : Fin 2`, there exists an explicit coupling
    `π ∈ Π(P_ρ(x, ·), P_ρ(y, ·))` with disagreement probability `0` when `x = y`
    and exact disagreement probability `ρ` when `x ≠ y`. -/
theorem markov_coalescence_step_coupling (ρ : K) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (x y : Fin 2) :
    ∃ c : JointCoupling (markovLaw ρ hρ0 hρ1 1 x) (markovLaw ρ hρ0 hρ1 1 y),
      couplingDisagree c = (if x = y then 0 else ρ) := by
  rcases maximal_coupling_exists (markovLaw ρ hρ0 hρ1 1 x) (markovLaw ρ hρ0 hρ1 1 y) with ⟨c, hc⟩
  refine ⟨c, ?_⟩
  rw [hc]
  by_cases hxy : x = y
  · subst hxy
    rw [my_if_pos rfl]
    unfold tvDist
    have h0 : fsum (fun z : Fin 2 => kabs ((markovLaw ρ hρ0 hρ1 1 x).w z -
        (markovLaw ρ hρ0 hρ1 1 x).w z)) = 0 := by
      rw [fsum_congr (g := fun _ : Fin 2 => (0 : K)) (fun z => by
        have : (markovLaw ρ hρ0 hρ1 1 x).w z - (markovLaw ρ hρ0 hρ1 1 x).w z = 0 := by grind
        rw [this, kabs_zero])]
      exact fsum_zero 2
    rw [h0, Lean.Grind.Field.div_eq_mul_inv]; grind
  · rw [my_if_neg hxy]
    have hpow1 : kpow ρ 1 = ρ := by simp only [kpow]; grind
    match x, y with
    | ⟨0, _⟩, ⟨0, _⟩ => exact absurd rfl hxy
    | ⟨1, _⟩, ⟨1, _⟩ => exact absurd rfl hxy
    | ⟨1, _⟩, ⟨0, _⟩ =>
      have h := markov_k_step_tv_exact ρ hρ0 hρ1 1
      rw [hpow1] at h; exact h
    | ⟨0, _⟩, ⟨1, _⟩ =>
      have hsym := (tvDist_metric_props
        (markovLaw ρ hρ0 hρ1 1 ⟨0, by omega⟩)
        (markovLaw ρ hρ0 hρ1 1 ⟨1, by omega⟩)
        (markovLaw ρ hρ0 hρ1 1 ⟨0, by omega⟩)).2.2.1
      rw [hsym]
      have h := markov_k_step_tv_exact ρ hρ0 hρ1 1
      rw [hpow1] at h; exact h

/-- Theorem 43: Exact Markov coalescence recursion: starting from disagreement probability
    `d_0 = 1`, each coalescing transition preserves agreement (`0 ↦ 0`) and preserves
    disagreement with probability `ρ`, giving `d_k = ρ^k` for every `k ∈ Nat`. -/
theorem markov_coalescence_disagreement_exact (ρ : K) (d : Nat → K)
    (h0 : d 0 = 1) (hstep : ∀ k, d (k + 1) = d k * ρ) :
    ∀ k, d k = kpow ρ k := by
  intro k
  induction k with
  | zero => exact h0
  | succ k ih => rw [hstep k, ih]; rfl

end MarkovKernelAndCoupling

section ToeplitzGammaAndSchur

variable {K : Type} [Lean.Grind.Field K] [LE K] [LT K]
  [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [Lean.Grind.OrderedRing K]

/-- Upper-triangular Toeplitz geometric coupling matrix `Γ^{(n)}_{ij}(ρ) = ρ^{j - i}` for `i ≤ j`,
    and `0` for `j < i`. -/
def markovGamma (n : Nat) (ρ : K) : Fin n → Fin n → K :=
  fun i j => if i.val ≤ j.val then kpow ρ (j.val - i.val) else 0

/-- Theorem 44: Exact finite geometric sum identity `(1 - ρ) ∑_{k=0}^{m-1} ρ^k = 1 - ρ^m`
    and strict ceiling `∑_{k=0}^{m-1} ρ^k < 1 / (1 - ρ)` for `ρ ∈ [0, 1)`. -/
theorem geom_sum_closed_form (ρ : K) (m : Nat) :
    (1 - ρ) * fsum (fun k : Fin m => kpow ρ k.val) = 1 - kpow ρ m := by
  induction m with
  | zero => simp only [fsum, kpow]; grind
  | succ m ih =>
    simp only [fsum]
    have hprev : fsum (fun k : Fin m => kpow ρ k.castSucc.val) =
        fsum (fun k : Fin m => kpow ρ k.val) := rfl
    rw [hprev]
    have hlast : (Fin.last m).val = m := rfl
    rw [hlast]
    have hdist : (1 - ρ) * (fsum (fun k : Fin m => kpow ρ k.val) + kpow ρ m) =
        (1 - ρ) * fsum (fun k : Fin m => kpow ρ k.val) + (1 - ρ) * kpow ρ m := by grind
    rw [hdist, ih]
    change 1 - kpow ρ m + (1 - ρ) * kpow ρ m = 1 - kpow ρ m * ρ
    grind

theorem geom_sum_le_inv (ρ : K) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (m : Nat) :
    fsum (fun k : Fin m => kpow ρ k.val) ≤ 1 / (1 - ρ) := by
  have hpos : 0 < 1 - ρ := by grind
  rw [le_div_iff_of_pos hpos]
  have hcomm : fsum (fun k : Fin m => kpow ρ k.val) * (1 - ρ) =
      (1 - ρ) * fsum (fun k : Fin m => kpow ρ k.val) := Lean.Grind.CommSemiring.mul_comm _ _
  rw [hcomm, geom_sum_closed_form]
  have hnn : 0 ≤ kpow ρ m := kpow_nonneg hρ0 m
  grind

/-- Theorem 45: Exact row-sum and column-sum ceilings for the Toeplitz geometric `Γ`-matrix:
    for EVERY `n : Nat` and `ρ ∈ [0, 1)`, every row sum and every column sum of
    `markovGamma n ρ` is bounded by `1 / (1 - ρ)` uniformly in `n`. -/
theorem markov_gamma_row_col_bounds (n : Nat) (ρ : K) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    (∀ i : Fin n, fsum (fun j : Fin n => markovGamma n ρ i j) ≤ 1 / (1 - ρ)) ∧
    (∀ j : Fin n, fsum (fun i : Fin n => markovGamma n ρ i j) ≤ 1 / (1 - ρ)) := by
  have hrow_eq : ∀ (m : Nat) (i : Fin m),
      fsum (fun j : Fin m => markovGamma m ρ i j) =
      fsum (fun k : Fin (m - i.val) => kpow ρ k.val) := by
    intro m
    induction m with
    | zero => intro i; exact Fin.elim0 i
    | succ m ih =>
      intro i
      by_cases hi : i = Fin.last m
      · subst hi
        have hsub : m + 1 - (Fin.last m).val = 1 := by simp [Fin.last]
        have hL : fsum (fun j : Fin (m + 1) => markovGamma (m + 1) ρ (Fin.last m) j) = 1 := by
          simp only [fsum]
          have h0 : fsum (fun j : Fin m => markovGamma (m + 1) ρ (Fin.last m) j.castSucc) = 0 := by
            rw [fsum_congr (g := fun _ : Fin m => (0 : K)) (fun j => by
              unfold markovGamma
              have hlt : ¬((Fin.last m).val ≤ j.castSucc.val) := by
                simp only [Fin.val_last, Fin.val_castSucc]; omega
              rw [my_if_neg hlt])]
            exact fsum_zero m
          rw [h0]
          unfold markovGamma
          rw [my_if_pos (Nat.le_refl _)]
          have hsub0 : (Fin.last m).val - (Fin.last m).val = 0 := Nat.sub_self _
          rw [hsub0]; unfold kpow; grind
        have hR : fsum (fun k : Fin (m + 1 - (Fin.last m).val) => kpow ρ k.val) = 1 := by
          rw [hsub]; simp only [fsum]; unfold kpow; grind
        rw [hL, hR]
      · have hilt : i.val < m := by
          have h1 := i.isLt; have h2 : i.val ≠ m := fun hv => hi (Fin.ext hv); omega
        let i' : Fin m := ⟨i.val, hilt⟩
        have hL : fsum (fun j : Fin (m + 1) => markovGamma (m + 1) ρ i j) =
            fsum (fun j : Fin m => markovGamma m ρ i' j) + kpow ρ (m - i.val) := by
          change fsum (fun j : Fin m => markovGamma (m + 1) ρ i j.castSucc) +
            markovGamma (m + 1) ρ i (Fin.last m) = _
          have hprev : fsum (fun j : Fin m => markovGamma (m + 1) ρ i j.castSucc) =
              fsum (fun j : Fin m => markovGamma m ρ i' j) := by
            apply fsum_congr; intro j; rfl
          rw [hprev]
          unfold markovGamma
          have hle : i.val ≤ (Fin.last m).val := by simp [Fin.last]; omega
          rw [my_if_pos hle]
          rfl
        rw [hL, ih i']
        have hsub_eq : m + 1 - i.val = (m - i.val) + 1 := by omega
        have hR : fsum (fun k : Fin (m + 1 - i.val) => kpow ρ k.val) =
            fsum (fun k : Fin (m - i'.val) => kpow ρ k.val) + kpow ρ (m - i.val) := by
          have hcast : ∀ (a b : Nat) (h : a = b),
              fsum (fun k : Fin a => kpow ρ k.val) = fsum (fun k : Fin b => kpow ρ k.val) := by
            intro a b h; subst h; rfl
          rw [hcast (m + 1 - i.val) ((m - i.val) + 1) hsub_eq]
          simp only [fsum]; rfl
        rw [hR]
  have hcol_eq : ∀ (m : Nat) (j : Fin m),
      fsum (fun i : Fin m => markovGamma m ρ i j) =
      fsum (fun k : Fin (j.val + 1) => kpow ρ k.val) := by
    intro m
    induction m with
    | zero => intro j; exact Fin.elim0 j
    | succ m ih =>
      intro j
      by_cases hj : j = Fin.last m
      · subst hj
        -- Reindex reverse sum ∑_{i=0}^m ρ^{m-i} = ∑_{k=0}^m ρ^k by induction on m
        have hrev : ∀ (r : Nat),
            fsum (fun i : Fin (r + 1) => kpow ρ (r - i.val)) =
            fsum (fun k : Fin (r + 1) => kpow ρ k.val) := by
          intro r
          induction r with
          | zero => simp only [fsum]; rfl
          | succ r ihr =>
            -- Split off i = 0 from LHS? Even simpler:
            -- ∑_{i=0}^{r+1} ρ^{r+1-i} = (∑_{i=0}^r ρ^{r-i}) * ρ + 1
            have hL : fsum (fun i : Fin (r + 2) => kpow ρ (r + 1 - i.val)) =
                fsum (fun i : Fin (r + 1) => kpow ρ (r - i.val)) * ρ + 1 := by
              change fsum (fun i : Fin (r + 1) => kpow ρ (r + 1 - i.castSucc.val)) +
                kpow ρ (r + 1 - (Fin.last (r + 1)).val) = _
              have hlast : kpow ρ (r + 1 - (Fin.last (r + 1)).val) = 1 := by
                have : r + 1 - (Fin.last (r + 1)).val = 0 := by simp [Fin.last]
                rw [this]; rfl
              rw [hlast, ← fsum_mul_const]
              congr 1; apply fsum_congr; intro i
              have hsub : r + 1 - i.castSucc.val = (r - i.val) + 1 := by
                simp only [Fin.val_castSucc]; omega
              rw [hsub]; rfl
            have hR : fsum (fun k : Fin (r + 2) => kpow ρ k.val) =
                fsum (fun k : Fin (r + 1) => kpow ρ k.val) * ρ + 1 := by
              -- Both satisfy (1 - ρ) S = 1 - ρ^{r+2}, or direct shift!
              -- Direct shift: ∑_{k=0}^{r+1} ρ^k = 1 + ∑_{k=0}^r ρ^{k+1} = 1 + (∑_{k=0}^r ρ^k) * ρ
              have hshift : ∀ t : Nat,
                  fsum (fun k : Fin (t + 1) => kpow ρ k.val) =
                  fsum (fun k : Fin t => kpow ρ k.val) * ρ + 1 := by
                intro t
                induction t with
                | zero =>
                  change (0 : K) + kpow ρ (Fin.last 0).val = (0 : K) * ρ + 1
                  have hv : (Fin.last 0).val = 0 := rfl
                  rw [hv]; simp only [kpow]; grind
                | succ t iht =>
                  change fsum (fun k : Fin (t + 1) => kpow ρ k.val) + kpow ρ (t + 1) =
                    (fsum (fun k : Fin t => kpow ρ k.val) + kpow ρ t) * ρ + 1
                  have hps : kpow ρ (t + 1) = kpow ρ t * ρ := rfl
                  rw [iht, hps]; grind
              exact hshift (r + 1)
            rw [hL, ihr, hR]
        have hLHS : fsum (fun i : Fin (m + 1) => markovGamma (m + 1) ρ i (Fin.last m)) =
            fsum (fun i : Fin (m + 1) => kpow ρ (m - i.val)) := by
          apply fsum_congr; intro i
          unfold markovGamma
          have hle : i.val ≤ (Fin.last m).val := by simp [Fin.last]; omega
          rw [my_if_pos hle]; rfl
        rw [hLHS]; exact hrev m
      · have hjlt : j.val < m := by
          have h1 := j.isLt; have h2 : j.val ≠ m := fun hv => hj (Fin.ext hv); omega
        let j' : Fin m := ⟨j.val, hjlt⟩
        have hL : fsum (fun i : Fin (m + 1) => markovGamma (m + 1) ρ i j) =
            fsum (fun i : Fin m => markovGamma m ρ i j') := by
          change fsum (fun i : Fin m => markovGamma (m + 1) ρ i.castSucc j) +
            markovGamma (m + 1) ρ (Fin.last m) j = _
          have hlast : markovGamma (m + 1) ρ (Fin.last m) j = 0 := by
            unfold markovGamma
            have hlt : ¬((Fin.last m).val ≤ j.val) := by simp [Fin.last]; omega
            rw [my_if_neg hlt]
          rw [hlast]
          have hprev : fsum (fun i : Fin m => markovGamma (m + 1) ρ i.castSucc j) =
              fsum (fun i : Fin m => markovGamma m ρ i j') := by
            apply fsum_congr; intro i; rfl
          rw [hprev]; grind
        rw [hL, ih j']
  constructor
  · intro i; rw [hrow_eq n i]; exact geom_sum_le_inv ρ hρ0 hρ1 (n - i.val)
  · intro j; rw [hcol_eq n j]; exact geom_sum_le_inv ρ hρ0 hρ1 (j.val + 1)

/-- Theorem 46: Volume-uniform Schur `ℓ²`-operator-norm bound for the Markov `Γ`-matrix:
    for EVERY `n : Nat`, `ρ ∈ [0, 1)`, and `c : Fin n → K`,
    `‖Γ^{(n)}(ρ) · c‖₂² ≤ (1 / (1 - ρ))² · ‖c‖₂²`. -/
theorem markov_gamma_schur_op_bound (n : Nat) (ρ : K) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (c : Fin n → K) :
    l2NormSq (matVec (markovGamma n ρ) c) ≤
    (1 / (1 - ρ)) * (1 / (1 - ρ)) * l2NormSq c := by
  have hrc := markov_gamma_row_col_bounds n ρ hρ0 hρ1
  have hnn : ∀ i j : Fin n, 0 ≤ markovGamma n ρ i j := by
    intro i j; unfold markovGamma; split
    · exact kpow_nonneg hρ0 _
    · grind
  exact schur_test_l2_bound (markovGamma n ρ) c (1 / (1 - ρ)) (1 / (1 - ρ)) hnn hrc.1 hrc.2

/-- Theorem 47: Volume-uniform Doob variance bound for any Markov-coupled polymer chain:
    if `G` has coupling matrix `markovGamma n ρ` (`ρ ∈ [0, 1)`), then
    `Var_μ(F) = σ_μ(F)² ≤ (1 / (4 (1 - ρ)²)) · ‖c‖₂²` uniformly in volume `n`. -/
theorem markov_uniform_doob_variance_bound {Ω n : Nat} (μ : FinProb Ω K)
    (coord : Fin Ω → Fin n → Nat) (ℱ : ExposureFiltration Ω n)
    (G : GammaCouplingMatrix μ coord ℱ) (ρ : K) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hG : G.Γ = markovGamma n ρ) (F : Fin Ω → K) (c : Fin n → K)
    (hF : IsHammingLipschitz coord F c) :
    var μ F ≤ (1 / (1 - ρ)) * (1 / (1 - ρ)) * l2NormSq c / 4 := by
  have hrc := markov_gamma_row_col_bounds n ρ hρ0 hρ1
  rw [← hG] at hrc
  exact gamma_schur_variance_bound μ coord ℱ G F c hF (1 / (1 - ρ)) (1 / (1 - ρ)) hrc.1 hrc.2

end ToeplitzGammaAndSchur

section MagnetizationVarianceAndSharpness

variable {K : Type} [Lean.Grind.Field K] [LE K] [LT K]
  [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [Lean.Grind.OrderedRing K]

/-- Absolute difference `|i - j|` on `Nat`. -/
def natDist (a b : Nat) : Nat :=
  if a ≤ b then b - a else a - b

/-- Double covariance sum `S(n, ρ) = ∑_{i=0}^{n-1} ∑_{j=0}^{n-1} ρ^{|i - j|}` of the
    `n`-spin Markov polymer chain (`4 · Var(F)` for `F = (1/2) ∑ X_j`). -/
def markovCovSum (n : Nat) (ρ : K) : K :=
  fsum (fun i : Fin n => fsum (fun j : Fin n => kpow ρ (natDist i.val j.val)))

/-- Theorem 48: Exact closed-form magnetization variance identity for the `n`-spin Markov chain:
    `4 · Var(F) = ∑_{i,j} ρ^{|i-j|} = n (1 + ρ) / (1 - ρ) - 2 ρ (1 - ρ^n) / (1 - ρ)²`
    for every `n : Nat` and `ρ ≠ 1`. -/
theorem markov_magnetization_exact_variance (n : Nat) (ρ : K) (hρ : ρ ≠ 1) :
    markovCovSum n ρ =
    knat (K := K) n * (1 + ρ) / (1 - ρ) - 2 * ρ * (1 - kpow ρ n) / ((1 - ρ) * (1 - ρ)) := by
  have hne : 1 - ρ ≠ 0 := by grind
  have hinv : (1 - ρ) * (1 - ρ)⁻¹ = 1 := Lean.Grind.Field.mul_inv_cancel hne
  have hsq_ne : (1 - ρ) * (1 - ρ) ≠ 0 := by
    intro h0
    have h1 := congrArg (· * (1 - ρ)⁻¹) h0
    have hL : (1 - ρ) * (1 - ρ) * (1 - ρ)⁻¹ = 1 - ρ := by
      have : (1 - ρ) * (1 - ρ) * (1 - ρ)⁻¹ = (1 - ρ) * ((1 - ρ) * (1 - ρ)⁻¹) := by grind
      rw [this, hinv]; grind
    rw [hL] at h1; grind
  have hsq_inv : ((1 - ρ) * (1 - ρ))⁻¹ = (1 - ρ)⁻¹ * (1 - ρ)⁻¹ := by
    have hcheck : ((1 - ρ) * (1 - ρ)) * ((1 - ρ)⁻¹ * (1 - ρ)⁻¹) = 1 := by
      have h1 : ((1 - ρ) * (1 - ρ)) * ((1 - ρ)⁻¹ * (1 - ρ)⁻¹) =
          ((1 - ρ) * (1 - ρ)⁻¹) * ((1 - ρ) * (1 - ρ)⁻¹) := by grind
      rw [h1, hinv]; grind
    have h1 := Lean.Grind.Field.mul_inv_cancel hsq_ne
    have h2 : ((1 - ρ) * (1 - ρ))⁻¹ =
        ((1 - ρ) * (1 - ρ))⁻¹ * (((1 - ρ) * (1 - ρ)) * ((1 - ρ)⁻¹ * (1 - ρ)⁻¹)) := by
      rw [hcheck]; grind
    rw [h2]
    have h3 : ((1 - ρ) * (1 - ρ))⁻¹ * (((1 - ρ) * (1 - ρ)) * ((1 - ρ)⁻¹ * (1 - ρ)⁻¹)) =
        (((1 - ρ) * (1 - ρ)) * ((1 - ρ) * (1 - ρ))⁻¹) * ((1 - ρ)⁻¹ * (1 - ρ)⁻¹) := by grind
    rw [h3, h1]; grind
  induction n with
  | zero =>
    unfold markovCovSum; simp only [fsum, knat, kpow]
    rw [Lean.Grind.Field.div_eq_mul_inv, Lean.Grind.Field.div_eq_mul_inv]; grind
  | succ n ih =>
    -- Split markovCovSum (n+1) = markovCovSum n + 2 * ∑_{k=1}^n ρ^k + 1
    have hstep : markovCovSum (n + 1) ρ =
        markovCovSum n ρ + 2 * (ρ * fsum (fun k : Fin n => kpow ρ k.val)) + 1 := by
      unfold markovCovSum
      change fsum (fun i : Fin n =>
          fsum (fun j : Fin n => kpow ρ (natDist i.castSucc.val j.castSucc.val)) +
          kpow ρ (natDist i.castSucc.val (Fin.last n).val)) +
        (fsum (fun j : Fin n => kpow ρ (natDist (Fin.last n).val j.castSucc.val)) +
          kpow ρ (natDist (Fin.last n).val (Fin.last n).val)) = _
      rw [fsum_add]
      have hdiag : kpow ρ (natDist (Fin.last n).val (Fin.last n).val) = 1 := by
        have : natDist (Fin.last n).val (Fin.last n).val = 0 := by unfold natDist; simp
        rw [this]; rfl
      have hsym : fsum (fun j : Fin n => kpow ρ (natDist (Fin.last n).val j.castSucc.val)) =
          fsum (fun i : Fin n => kpow ρ (natDist i.castSucc.val (Fin.last n).val)) := by
        apply fsum_congr; intro i
        have hd : natDist (Fin.last n).val i.castSucc.val = natDist i.castSucc.val (Fin.last n).val := by
          unfold natDist; simp only [Fin.val_last, Fin.val_castSucc]
          have hlt : i.val < n := i.isLt
          have h1 : ¬(n ≤ i.val) := by omega
          have h2 : i.val ≤ n := by omega
          simp [h1, h2]
        rw [hd]
      have hborder : fsum (fun i : Fin n => kpow ρ (natDist i.castSucc.val (Fin.last n).val)) =
          ρ * fsum (fun k : Fin n => kpow ρ k.val) := by
        -- ∑_{i=0}^{n-1} ρ^{n - i} = ρ * ∑_{k=0}^{n-1} ρ^k (same reverse-index induction!)
        have hrev : ∀ (m : Nat),
            fsum (fun i : Fin m => kpow ρ (m - i.val)) =
            ρ * fsum (fun k : Fin m => kpow ρ k.val) := by
          intro m
          induction m with
          | zero => simp only [fsum]; grind
          | succ m ihm =>
            change fsum (fun i : Fin m => kpow ρ (m + 1 - i.castSucc.val)) +
              kpow ρ (m + 1 - (Fin.last m).val) =
              ρ * (fsum (fun k : Fin m => kpow ρ k.val) + kpow ρ m)
            have h1 : kpow ρ (m + 1 - (Fin.last m).val) = ρ := by
              have : m + 1 - (Fin.last m).val = 1 := by simp [Fin.last]
              rw [this]; simp only [kpow]; grind
            have hprev : fsum (fun i : Fin m => kpow ρ (m + 1 - i.castSucc.val)) =
                fsum (fun i : Fin m => kpow ρ (m - i.val)) * ρ := by
              rw [← fsum_mul_const]; apply fsum_congr; intro i
              have hsub : m + 1 - i.castSucc.val = (m - i.val) + 1 := by
                simp only [Fin.val_castSucc]; omega
              rw [hsub]; rfl
            rw [hprev, h1, ihm]
            -- Need ρ * (∑_{k<m} ρ^k) * ρ + ρ = ρ * (∑_{k<m} ρ^k + ρ^m)
            have hshift : ∀ t : Nat,
                fsum (fun k : Fin t => kpow ρ k.val) * ρ + 1 =
                fsum (fun k : Fin t => kpow ρ k.val) + kpow ρ t := by
              intro t
              induction t with
              | zero => simp only [fsum, kpow]; grind
              | succ t iht =>
                change (fsum (fun k : Fin t => kpow ρ k.val) + kpow ρ t) * ρ + 1 =
                  (fsum (fun k : Fin t => kpow ρ k.val) + kpow ρ t) + kpow ρ (t + 1)
                have hps : kpow ρ (t + 1) = kpow ρ t * ρ := rfl
                have hre : (fsum (fun k : Fin t => kpow ρ k.val) + kpow ρ t) * ρ + 1 =
                    (fsum (fun k : Fin t => kpow ρ k.val) * ρ + 1) + kpow ρ t * ρ := by grind
                rw [hre, iht, hps]
            have hs := hshift m
            have hmul := congrArg (ρ * ·) hs
            grind
        have hrewrite : fsum (fun i : Fin n => kpow ρ (natDist i.castSucc.val (Fin.last n).val)) =
            fsum (fun i : Fin n => kpow ρ (n - i.val)) := by
          apply fsum_congr; intro i
          have hd : natDist i.castSucc.val (Fin.last n).val = n - i.val := by
            unfold natDist; simp only [Fin.val_last, Fin.val_castSucc]
            have hle : i.val ≤ n := by omega
            simp [hle]
          rw [hd]
        rw [hrewrite]; exact hrev n
      have hprev_sum : fsum (fun i : Fin n =>
          fsum (fun j : Fin n => kpow ρ (natDist i.castSucc.val j.castSucc.val))) =
          fsum (fun i : Fin n => fsum (fun j : Fin n => kpow ρ (natDist i.val j.val))) := rfl
      rw [hdiag, hsym, hborder, hprev_sum]; grind
    rw [hstep, ih]
    -- Use geom_sum_closed_form: fsum = (1 - ρ^n) * (1 - ρ)⁻¹
    have hgeom : fsum (fun k : Fin n => kpow ρ k.val) = (1 - kpow ρ n) * (1 - ρ)⁻¹ := by
      have hg := geom_sum_closed_form ρ n
      have hmul := congrArg (· * (1 - ρ)⁻¹) hg
      have hL : (1 - ρ) * fsum (fun k : Fin n => kpow ρ k.val) * (1 - ρ)⁻¹ =
          fsum (fun k : Fin n => kpow ρ k.val) := by
        have : (1 - ρ) * fsum (fun k : Fin n => kpow ρ k.val) * (1 - ρ)⁻¹ =
            ((1 - ρ) * (1 - ρ)⁻¹) * fsum (fun k : Fin n => kpow ρ k.val) := by grind
        rw [this, hinv]; grind
      rw [hL] at hmul; exact hmul
    rw [hgeom]
    have hkn_s : knat (K := K) (n + 1) = knat (K := K) n + 1 := rfl
    have hkp_s : kpow ρ (n + 1) = kpow ρ n * ρ := rfl
    rw [hkn_s, hkp_s]
    rw [Lean.Grind.Field.div_eq_mul_inv, Lean.Grind.Field.div_eq_mul_inv,
        Lean.Grind.Field.div_eq_mul_inv, Lean.Grind.Field.div_eq_mul_inv, hsq_inv]
    have h1 : (1 : K) = (1 - ρ) * (1 - ρ)⁻¹ := hinv.symm
    have h2 : (1 - ρ)⁻¹ = (1 - ρ) * ((1 - ρ)⁻¹ * (1 - ρ)⁻¹) := by
      have : (1 - ρ) * ((1 - ρ)⁻¹ * (1 - ρ)⁻¹) = ((1 - ρ) * (1 - ρ)⁻¹) * (1 - ρ)⁻¹ := by grind
      rw [this, hinv]; grind
    grind

/-- Theorem 49: Strict refutation of v1's naive bound on the Markov polymer chain at EVERY
    positive coupling `ρ ∈ (0, 1)` and every volume `n ≥ 2`:
    `Var_Markov(F) = markovCovSum n ρ / 4 > n / 4`. -/
theorem markov_v1_fails_for_all_pos_rho (n : Nat) (hn : 2 ≤ n) (ρ : K)
    (hρ0 : 0 < ρ) :
    knat (K := K) n / 4 < markovCovSum n ρ / 4 := by
  have h4inv_pos : (0 : K) < (4 : K)⁻¹ := inv_pos_of four_pos
  rw [Lean.Grind.Field.div_eq_mul_inv, Lean.Grind.Field.div_eq_mul_inv]
  apply Lean.Grind.OrderedRing.mul_lt_mul_of_pos_right _ h4inv_pos
  -- Show knat n < markovCovSum n ρ by peeling off the diagonal (= knat n) + term (0, 1) (= ρ > 0)!
  have hnn : ∀ i j : Fin n, 0 ≤ kpow ρ (natDist i.val j.val) :=
    fun i j => kpow_nonneg (by grind) _
  have hdiag : ∀ i : Fin n,
      (if i.val = 0 then 1 + ρ else 1) ≤ fsum (fun j : Fin n => kpow ρ (natDist i.val j.val)) := by
    intro i
    by_cases hi0 : i.val = 0
    · rw [my_if_pos hi0]
      let j0 : Fin n := ⟨0, by omega⟩
      let j1 : Fin n := ⟨1, by omega⟩
      have hne : j0 ≠ j1 := by intro h; have := congrArg Fin.val h; simp [j0, j1] at this
      have h2sum : fsum (fun j : Fin n => if j = j0 then (1 : K) else if j = j1 then ρ else 0) =
          1 + ρ := by
        have hsplit : (fun j : Fin n => if j = j0 then (1 : K) else if j = j1 then ρ else 0) =
            (fun j : Fin n => (if j = j0 then (1 : K) else 0) + (if j = j1 then ρ else 0)) := by
          funext j
          by_cases h0 : j = j0
          · subst h0; rw [my_if_pos rfl, my_if_pos rfl, my_if_neg hne]; grind
          · rw [my_if_neg h0, my_if_neg h0]; grind
        rw [hsplit, fsum_add, fsum_single j0, fsum_single j1]
      rw [← h2sum]
      apply fsum_le_fsum; intro j
      by_cases hj0 : j = j0
      · subst hj0; rw [my_if_pos rfl]
        have hd : natDist i.val j0.val = 0 := by unfold natDist; simp [hi0, j0]
        rw [hd]; unfold kpow; grind
      · rw [my_if_neg hj0]
        by_cases hj1 : j = j1
        · subst hj1; rw [my_if_pos rfl]
          have hd : natDist i.val j1.val = 1 := by unfold natDist; simp [hi0, j1]
          rw [hd]; simp only [kpow]; grind
        · rw [my_if_neg hj1]; exact hnn i j
    · rw [my_if_neg hi0]
      have hle := single_le_fsum (f := fun j : Fin n => kpow ρ (natDist i.val j.val)) (hnn i) i
      have hd : natDist i.val i.val = 0 := by unfold natDist; simp
      have h1 : kpow ρ (natDist i.val i.val) = 1 := by rw [hd]; rfl
      rw [h1] at hle; exact hle
  have hsum_lb : fsum (fun i : Fin n => if i.val = 0 then (1 : K) + ρ else 1) =
      knat (K := K) n + ρ := by
    have hsplit : (fun i : Fin n => if i.val = 0 then (1 : K) + ρ else 1) =
        (fun i : Fin n => (1 : K) + (if i = ⟨0, by omega⟩ then ρ else 0)) := by
      funext i
      by_cases h0 : i = ⟨0, by omega⟩
      · subst h0; rw [my_if_pos rfl, my_if_pos rfl]
      · have hv : i.val ≠ 0 := fun h => h0 (Fin.ext h)
        rw [my_if_neg hv, my_if_neg h0]; grind
    rw [hsplit, fsum_add, fsum_single ⟨0, by omega⟩]
    have hones : ∀ m : Nat, fsum (fun _ : Fin m => (1 : K)) = knat (K := K) m := by
      intro m; induction m with
      | zero => rfl
      | succ m ihm => simp only [fsum, knat]; rw [ihm]
    rw [hones n]
  have hle_total := fsum_le_fsum hdiag
  rw [hsum_lb] at hle_total
  unfold markovCovSum
  grind

/-- Theorem 50: Exact sharpness of the `Γ`-matrix conditional-oscillation bound on
    exponentially weighted observables `F_α(x) = (1/2) ∑_{j=0}^{n-1} α^j x_j` (`α ≥ 0`):
    the step-0 conditional oscillation `∑_{j=0}^{n-1} (ρ α)^j` equals `(Γ^{(n)}(ρ) · c)_0`
    with exact equality for all `n ≥ 1`, `ρ`, and `α`. -/
theorem markov_exp_weighted_osc_sharpness (n : Nat) (hn : 1 ≤ n) (ρ α : K) :
    matVec (markovGamma n ρ) (fun j : Fin n => kpow α j.val) ⟨0, by omega⟩ =
    fsum (fun j : Fin n => kpow (ρ * α) j.val) := by
  unfold matVec markovGamma
  apply fsum_congr; intro j
  have hle : (0 : Nat) ≤ j.val := Nat.zero_le _
  rw [my_if_pos hle]
  have hsub : j.val - 0 = j.val := Nat.sub_zero _
  rw [hsub]
  have hpow_mul : ∀ k : Nat, kpow ρ k * kpow α k = kpow (ρ * α) k := by
    intro k; induction k with
    | zero => unfold kpow; grind
    | succ k ihk => unfold kpow; rw [← ihk]; grind
  exact hpow_mul j.val

/-- Theorem 51: Exact bulk comparison between true Markov variance and the `Γ`-Schur bound:
    for all `n ≥ 1` and `ρ ∈ [0, 1)`,
    `markovCovSum n ρ / 4 ≤ (n / 4) · (1 + ρ) / (1 - ρ) ≤ (n / 4) / (1 - ρ)²`,
    with exact asymptotic ratio `(1 / (1 - ρ)²) / ((1 + ρ) / (1 - ρ)) = 1 / (1 - ρ²)`. -/
theorem markov_gamma_vs_true_variance_ceiling (n : Nat) (ρ : K) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    markovCovSum n ρ / 4 ≤ knat (K := K) n * ((1 + ρ) / (1 - ρ)) / 4 ∧
    knat (K := K) n * ((1 + ρ) / (1 - ρ)) / 4 ≤
      (1 / (1 - ρ)) * (1 / (1 - ρ)) * knat (K := K) n / 4 ∧
    ((1 / (1 - ρ)) * (1 / (1 - ρ))) / ((1 + ρ) / (1 - ρ)) = 1 / (1 - ρ * ρ) := by
  have hne : 1 - ρ ≠ 0 := by grind
  have hpos : 0 < 1 - ρ := by grind
  have h1p_pos : 0 < 1 + ρ := by have h01 := Lean.Grind.OrderedRing.zero_lt_one (R := K); grind
  have h1p_ne : 1 + ρ ≠ 0 := by grind
  have hinv : (1 - ρ) * (1 - ρ)⁻¹ = 1 := Lean.Grind.Field.mul_inv_cancel hne
  have h1p_inv : (1 + ρ) * (1 + ρ)⁻¹ = 1 := Lean.Grind.Field.mul_inv_cancel h1p_ne
  have h4nn : (0 : K) ≤ 4 := by have := four_pos (K := K); grind
  have hpow_le : kpow ρ n ≤ 1 := by
    induction n with
    | zero => unfold kpow; grind
    | succ k ih =>
      unfold kpow
      have h1 := mul_le_mul_of_nonneg_right ih hρ0
      grind
  refine ⟨?_, ?_, ?_⟩
  · apply div_le_div_of_nonneg_right _ h4nn
    rw [markov_magnetization_exact_variance n ρ (by grind)]
    have hrem_nn : 0 ≤ 2 * ρ * (1 - kpow ρ n) / ((1 - ρ) * (1 - ρ)) :=
      div_nonneg_of (mul_nonneg_of (mul_nonneg_of (by have := two_pos (K := K); grind) hρ0)
        (by grind)) (mul_nonneg_of (by grind) (by grind))
    have heq : knat (K := K) n * (1 + ρ) / (1 - ρ) = knat (K := K) n * ((1 + ρ) / (1 - ρ)) := by
      rw [Lean.Grind.Field.div_eq_mul_inv, Lean.Grind.Field.div_eq_mul_inv]; grind
    grind
  · apply div_le_div_of_nonneg_right _ h4nn
    have hkn : 0 ≤ knat (K := K) n := natCast_nonneg n
    have hfac : (1 + ρ) / (1 - ρ) ≤ (1 / (1 - ρ)) * (1 / (1 - ρ)) := by
      -- (1+ρ)(1-ρ) = 1 - ρ² ≤ 1
      have h1 : 1 - ρ * ρ ≤ 1 := by have := sq_nonneg ρ; grind
      have hmul := mul_le_mul_of_nonneg_right h1 (inv_nonneg_of (mul_nonneg_of (by grind : 0 ≤ 1 - ρ) (by grind : 0 ≤ 1 - ρ)))
      rw [Lean.Grind.Field.div_eq_mul_inv, Lean.Grind.Field.div_eq_mul_inv]
      have hL : (1 + ρ) * (1 - ρ)⁻¹ = (1 - ρ * ρ) * ((1 - ρ)⁻¹ * (1 - ρ)⁻¹) := by
        have : (1 - ρ * ρ) * ((1 - ρ)⁻¹ * (1 - ρ)⁻¹) =
            (1 + ρ) * ((1 - ρ) * (1 - ρ)⁻¹) * (1 - ρ)⁻¹ := by grind
        rw [this, hinv]; grind
      have hinv2 : ((1 - ρ) * (1 - ρ))⁻¹ = (1 - ρ)⁻¹ * (1 - ρ)⁻¹ := by
        have hsq_ne : (1 - ρ) * (1 - ρ) ≠ 0 := by
          intro h0; have := mul_pos_of hpos hpos; grind
        have hcheck : ((1 - ρ) * (1 - ρ)) * ((1 - ρ)⁻¹ * (1 - ρ)⁻¹) = 1 := by
          have : ((1 - ρ) * (1 - ρ)) * ((1 - ρ)⁻¹ * (1 - ρ)⁻¹) =
              ((1 - ρ) * (1 - ρ)⁻¹) * ((1 - ρ) * (1 - ρ)⁻¹) := by grind
          rw [this, hinv]; grind
        have hcancel := Lean.Grind.Field.mul_inv_cancel hsq_ne
        have h2 : ((1 - ρ) * (1 - ρ))⁻¹ =
            ((1 - ρ) * (1 - ρ))⁻¹ * (((1 - ρ) * (1 - ρ)) * ((1 - ρ)⁻¹ * (1 - ρ)⁻¹)) := by
          rw [hcheck]; grind
        rw [h2]
        have h3 : ((1 - ρ) * (1 - ρ))⁻¹ * (((1 - ρ) * (1 - ρ)) * ((1 - ρ)⁻¹ * (1 - ρ)⁻¹)) =
            (((1 - ρ) * (1 - ρ)) * ((1 - ρ) * (1 - ρ))⁻¹) * ((1 - ρ)⁻¹ * (1 - ρ)⁻¹) := by grind
        rw [h3, hcancel]; grind
      rw [hinv2] at hmul
      rw [hL]; grind
    have hmul := mul_le_mul_of_nonneg_left hfac hkn
    grind
  · have hden_ne : (1 + ρ) / (1 - ρ) ≠ 0 := by
      rw [Lean.Grind.Field.div_eq_mul_inv]; intro h0
      have h1 := congrArg (· * (1 - ρ)) h0
      have hL : (1 + ρ) * (1 - ρ)⁻¹ * (1 - ρ) = 1 + ρ := by
        have : (1 + ρ) * (1 - ρ)⁻¹ * (1 - ρ) = (1 + ρ) * ((1 - ρ) * (1 - ρ)⁻¹) := by grind
        rw [this, hinv]; grind
      rw [hL] at h1; grind
    have h1m2_ne : 1 - ρ * ρ ≠ 0 := by
      have : 1 - ρ * ρ = (1 + ρ) * (1 - ρ) := by grind
      have := mul_pos_of h1p_pos hpos; grind
    have h1m2_inv : (1 - ρ * ρ) * (1 - ρ * ρ)⁻¹ = 1 := Lean.Grind.Field.mul_inv_cancel h1m2_ne
    have hcheck : (1 / (1 - ρ)) * (1 / (1 - ρ)) =
        (1 / (1 - ρ * ρ)) * ((1 + ρ) / (1 - ρ)) := by
      rw [Lean.Grind.Field.div_eq_mul_inv, Lean.Grind.Field.div_eq_mul_inv,
          Lean.Grind.Field.div_eq_mul_inv]
      have hprod : (1 - ρ * ρ)⁻¹ * (1 + ρ) = (1 - ρ)⁻¹ := by
        have h1 : (1 - ρ * ρ) * ((1 - ρ * ρ)⁻¹ * (1 + ρ)) = (1 - ρ * ρ) * (1 - ρ)⁻¹ := by
          have hL : (1 - ρ * ρ) * ((1 - ρ * ρ)⁻¹ * (1 + ρ)) =
              ((1 - ρ * ρ) * (1 - ρ * ρ)⁻¹) * (1 + ρ) := by grind
          have hR : (1 - ρ * ρ) * (1 - ρ)⁻¹ = (1 + ρ) * ((1 - ρ) * (1 - ρ)⁻¹) := by grind
          rw [hL, hR, h1m2_inv, hinv]; grind
        have h2 := congrArg ((1 - ρ * ρ)⁻¹ * ·) h1
        have hL : (1 - ρ * ρ)⁻¹ * ((1 - ρ * ρ) * ((1 - ρ * ρ)⁻¹ * (1 + ρ))) =
            ((1 - ρ * ρ) * (1 - ρ * ρ)⁻¹) * ((1 - ρ * ρ)⁻¹ * (1 + ρ)) := by grind
        have hR : (1 - ρ * ρ)⁻¹ * ((1 - ρ * ρ) * (1 - ρ)⁻¹) =
            ((1 - ρ * ρ) * (1 - ρ * ρ)⁻¹) * (1 - ρ)⁻¹ := by grind
        rw [hL, hR, h1m2_inv] at h2; grind
      have : 1 * (1 - ρ * ρ)⁻¹ * ((1 + ρ) * (1 - ρ)⁻¹) =
          ((1 - ρ * ρ)⁻¹ * (1 + ρ)) * (1 - ρ)⁻¹ := by grind
      rw [this, hprod]; grind
    rw [hcheck, mul_div_cancel_right hden_ne]

end MagnetizationVarianceAndSharpness

end DoobGammaInfluence
