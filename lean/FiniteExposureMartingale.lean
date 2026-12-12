/-!
# Module 1: Finite Exposure Filtrations and Exact Doob Martingale Theory

Standalone zero-Mathlib Lean 4.36.0 formalization of finite exposure filtrations,
conditional expectation over arbitrary dependent probability measures, exact
Doob martingale telescoping, measure-independent covariance identities, the
conditional Bhatia–Davis variance refinement, and the corrected measure-independent
conditional-oscillation Doob increment inequality.

All general results hold over an arbitrary linearly ordered field `K`
(`Lean.Grind.Field K`, `Std.IsLinearOrder K`, `Lean.Grind.OrderedRing K`),
instantiated concretely by `Rat`.
-/

namespace DoobGammaInfluence

set_option linter.unusedSectionVars false

section OrderedFieldBasics

variable {K : Type} [Lean.Grind.Field K] [LE K] [LT K]
  [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [Lean.Grind.OrderedRing K]


theorem my_if_pos {c : Prop} {inst : Decidable c} {a b : K} (h : c) :
    (@ite K c inst a b) = a := by
  cases inst with
  | isTrue _ => rfl
  | isFalse hn => exact absurd h hn

theorem my_if_neg {c : Prop} {inst : Decidable c} {a b : K} (h : ¬c) :
    (@ite K c inst a b) = b := by
  cases inst with
  | isTrue ht => exact absurd ht h
  | isFalse _ => rfl

theorem mul_nonneg_of {a b : K} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := by
  by_cases ha0 : a = 0
  · subst ha0; grind
  · by_cases hb0 : b = 0
    · subst hb0; grind
    · have ha' : 0 < a := by grind
      have hb' : 0 < b := by grind
      have h : 0 * b < a * b := Lean.Grind.OrderedRing.mul_lt_mul_of_pos_right ha' hb'
      grind

theorem mul_pos_of {a b : K} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
  have h : 0 * b < a * b := Lean.Grind.OrderedRing.mul_lt_mul_of_pos_right ha hb
  grind

theorem mul_le_mul_of_nonneg_left {a b c : K} (hab : a ≤ b) (hc : 0 ≤ c) : c * a ≤ c * b := by
  have h : 0 ≤ c * (b - a) := mul_nonneg_of hc (by grind)
  grind

theorem mul_le_mul_of_nonneg_right {a b c : K} (hab : a ≤ b) (hc : 0 ≤ c) : a * c ≤ b * c := by
  have h : 0 ≤ (b - a) * c := mul_nonneg_of (by grind) hc
  grind

theorem sq_nonneg (a : K) : 0 ≤ a * a := by
  have h : 0 ≤ a ∨ a ≤ 0 := Std.IsLinearOrder.le_total 0 a
  rcases h with h | h
  · exact mul_nonneg_of h h
  · have h' : 0 ≤ -a := by grind
    have hmul : 0 ≤ (-a) * (-a) := mul_nonneg_of h' h'
    grind

theorem inv_pos_of {a : K} (ha : 0 < a) : 0 < a⁻¹ := by
  have htot : 0 < a⁻¹ ∨ a⁻¹ ≤ 0 := by
    rcases Std.IsLinearOrder.le_total a⁻¹ 0 with h | h
    · exact Or.inr h
    · by_cases h0 : a⁻¹ = 0
      · exact Or.inr (by grind)
      · exact Or.inl (by grind)
  rcases htot with h | h
  · exact h
  · have hmul : a * a⁻¹ ≤ a * 0 := mul_le_mul_of_nonneg_left h (by grind)
    have hone : a * a⁻¹ = 1 := Lean.Grind.Field.mul_inv_cancel (by grind)
    have h01 : (0 : K) < 1 := Lean.Grind.OrderedRing.zero_lt_one
    grind

theorem inv_nonneg_of {a : K} (ha : 0 ≤ a) : 0 ≤ a⁻¹ := by
  by_cases h0 : a = 0
  · subst h0; rw [Lean.Grind.Field.inv_zero]; grind
  · have hp : 0 < a := by grind
    have hi : 0 < a⁻¹ := inv_pos_of hp
    grind

theorem div_nonneg_of {a b : K} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a / b := by
  rw [Lean.Grind.Field.div_eq_mul_inv]
  exact mul_nonneg_of ha (inv_nonneg_of hb)

theorem div_le_div_of_nonneg_right {a b c : K} (hab : a ≤ b) (hc : 0 ≤ c) : a / c ≤ b / c := by
  rw [Lean.Grind.Field.div_eq_mul_inv, Lean.Grind.Field.div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right hab (inv_nonneg_of hc)

theorem mul_div_cancel_right {a b : K} (hb : b ≠ 0) : a * b / b = a := by
  rw [Lean.Grind.Field.div_eq_mul_inv]
  have h1 : b * b⁻¹ = 1 := Lean.Grind.Field.mul_inv_cancel hb
  have h2 : a * b * b⁻¹ = a * (b * b⁻¹) := Lean.Grind.Semiring.mul_assoc a b b⁻¹
  rw [h2, h1, Lean.Grind.Semiring.mul_one]

theorem div_mul_cancel_right {a b : K} (hb : b ≠ 0) : a / b * b = a := by
  rw [Lean.Grind.Field.div_eq_mul_inv]
  have h1 : b * b⁻¹ = 1 := Lean.Grind.Field.mul_inv_cancel hb
  grind

theorem div_self_eq_one {a : K} (ha : a ≠ 0) : a / a = 1 := by
  rw [Lean.Grind.Field.div_eq_mul_inv]
  exact Lean.Grind.Field.mul_inv_cancel ha

theorem le_div_iff_of_pos {a b c : K} (hc : 0 < c) : a ≤ b / c ↔ a * c ≤ b := by
  constructor
  · intro h
    have h1 := mul_le_mul_of_nonneg_right h (by grind : 0 ≤ c)
    rw [div_mul_cancel_right (by grind : c ≠ 0)] at h1
    exact h1
  · intro h
    have h1 := div_le_div_of_nonneg_right h (by grind : 0 ≤ c)
    rw [mul_div_cancel_right (by grind : c ≠ 0)] at h1
    exact h1

theorem div_le_iff_of_pos {a b c : K} (hc : 0 < c) : a / c ≤ b ↔ a ≤ b * c := by
  constructor
  · intro h
    have h1 := mul_le_mul_of_nonneg_right h (by grind : 0 ≤ c)
    rw [div_mul_cancel_right (by grind : c ≠ 0)] at h1
    exact h1
  · intro h
    have h1 := div_le_div_of_nonneg_right h (by grind : 0 ≤ c)
    rw [mul_div_cancel_right (by grind : c ≠ 0)] at h1
    exact h1

theorem two_pos : (0 : K) < 2 := by
  have h01 : (0 : K) < 1 := Lean.Grind.OrderedRing.zero_lt_one
  grind

theorem four_pos : (0 : K) < 4 := by
  have h01 : (0 : K) < 1 := Lean.Grind.OrderedRing.zero_lt_one
  grind

theorem four_ne_zero : (4 : K) ≠ 0 := by
  have h := four_pos (K := K)
  grind

theorem two_ne_zero : (2 : K) ≠ 0 := by
  have h := two_pos (K := K)
  grind

/-- Classical absolute value over any linearly ordered field. -/
noncomputable def kabs (x : K) : K :=
  @ite K (0 ≤ x) (Classical.propDecidable _) x (-x)

theorem kabs_nonneg (x : K) : 0 ≤ kabs x := by
  unfold kabs
  split
  · assumption
  · rename_i h
    have htot := Std.IsLinearOrder.le_total 0 x
    grind

theorem le_kabs (x : K) : x ≤ kabs x := by
  unfold kabs
  split
  · grind
  · rename_i h
    have htot := Std.IsLinearOrder.le_total 0 x
    grind

theorem neg_le_kabs (x : K) : -x ≤ kabs x := by
  unfold kabs
  split
  · grind
  · grind

theorem kabs_le_iff {x b : K} : kabs x ≤ b ↔ (-b ≤ x ∧ x ≤ b) := by
  unfold kabs
  split
  · grind
  · rename_i h
    have htot := Std.IsLinearOrder.le_total 0 x
    grind

theorem kabs_of_nonneg {x : K} (hx : 0 ≤ x) : kabs x = x := by
  unfold kabs
  simp [hx]

theorem kabs_of_nonpos {x : K} (hx : x ≤ 0) : kabs x = -x := by
  unfold kabs
  split
  · grind
  · rfl

theorem kabs_neg (x : K) : kabs (-x) = kabs x := by
  have h := Std.IsLinearOrder.le_total 0 x
  rcases h with h | h
  · rw [kabs_of_nonneg h, kabs_of_nonpos (by grind)]; grind
  · rw [kabs_of_nonpos h, kabs_of_nonneg (by grind)]

theorem kabs_add_le (x y : K) : kabs (x + y) ≤ kabs x + kabs y := by
  rw [kabs_le_iff]
  have hx1 := le_kabs x; have hx2 := neg_le_kabs x
  have hy1 := le_kabs y; have hy2 := neg_le_kabs y
  grind

theorem kabs_mul (x y : K) : kabs (x * y) = kabs x * kabs y := by
  rcases Std.IsLinearOrder.le_total 0 x with hx | hx <;>
  rcases Std.IsLinearOrder.le_total 0 y with hy | hy
  · rw [kabs_of_nonneg hx, kabs_of_nonneg hy, kabs_of_nonneg (mul_nonneg_of hx hy)]
  · have hxy : x * y ≤ 0 := by
      have := mul_nonneg_of hx (by grind : 0 ≤ -y); grind
    rw [kabs_of_nonneg hx, kabs_of_nonpos hy, kabs_of_nonpos hxy]; grind
  · have hxy : x * y ≤ 0 := by
      have := mul_nonneg_of (by grind : 0 ≤ -x) hy; grind
    rw [kabs_of_nonpos hx, kabs_of_nonneg hy, kabs_of_nonpos hxy]; grind
  · have hxy : 0 ≤ x * y := by
      have := mul_nonneg_of (by grind : 0 ≤ -x) (by grind : 0 ≤ -y); grind
    rw [kabs_of_nonpos hx, kabs_of_nonpos hy, kabs_of_nonneg hxy]; grind

theorem kabs_sq (x : K) : kabs x * kabs x = x * x := by
  rcases Std.IsLinearOrder.le_total 0 x with hx | hx
  · rw [kabs_of_nonneg hx]
  · rw [kabs_of_nonpos hx]; grind

theorem kabs_zero : kabs (0 : K) = 0 := kabs_of_nonneg (by grind)

theorem kabs_sub_comm (x y : K) : kabs (x - y) = kabs (y - x) := by
  have : x - y = -(y - x) := by grind
  rw [this, kabs_neg]

theorem bhatia_davis_alg (m M μ : K) :
    (M - μ) * (μ - m) ≤ (M - m) * (M - m) / 4 := by
  rw [le_div_iff_of_pos four_pos]
  have hsq : 0 ≤ (M + m - 2 * μ) * (M + m - 2 * μ) := sq_nonneg _
  grind

end OrderedFieldBasics

section FiniteSums

variable {K : Type} [Lean.Grind.Field K] [LE K] [LT K]
  [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [Lean.Grind.OrderedRing K]

/-- Finite sum over `Fin n`. -/
def fsum : {n : Nat} → (Fin n → K) → K
  | 0, _ => 0
  | n + 1, f => fsum (fun i : Fin n => f i.castSucc) + f (Fin.last n)

theorem fsum_zero (n : Nat) : fsum (K := K) (fun _ : Fin n => (0 : K)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [fsum, ih]; grind

theorem fsum_congr {n : Nat} {f g : Fin n → K} (h : ∀ i, f i = g i) : fsum f = fsum g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [fsum]
    rw [ih (fun i => h i.castSucc), h (Fin.last n)]

theorem fsum_add {n : Nat} (f g : Fin n → K) :
    fsum (fun i => f i + g i) = fsum f + fsum g := by
  induction n with
  | zero => simp only [fsum]; grind
  | succ n ih =>
    simp only [fsum]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    grind

theorem fsum_sub {n : Nat} (f g : Fin n → K) :
    fsum (fun i => f i - g i) = fsum f - fsum g := by
  induction n with
  | zero => simp only [fsum]; grind
  | succ n ih =>
    simp only [fsum]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    grind

theorem fsum_neg {n : Nat} (f : Fin n → K) :
    fsum (fun i => -f i) = -fsum f := by
  induction n with
  | zero => simp only [fsum]; grind
  | succ n ih =>
    simp only [fsum]
    rw [ih (fun i => f i.castSucc)]
    grind

theorem fsum_const_mul {n : Nat} (c : K) (f : Fin n → K) :
    fsum (fun i => c * f i) = c * fsum f := by
  induction n with
  | zero => simp only [fsum]; grind
  | succ n ih =>
    simp only [fsum]
    rw [ih (fun i => f i.castSucc)]
    grind

theorem fsum_mul_const {n : Nat} (f : Fin n → K) (c : K) :
    fsum (fun i => f i * c) = fsum f * c := by
  induction n with
  | zero => simp only [fsum]; grind
  | succ n ih =>
    simp only [fsum]
    rw [ih (fun i => f i.castSucc)]
    grind

theorem fsum_div_const {n : Nat} (f : Fin n → K) (c : K) :
    fsum (fun i => f i / c) = fsum f / c := by
  have h1 : fsum (fun i => f i / c) = fsum (fun i => f i * c⁻¹) :=
    fsum_congr (fun i => Lean.Grind.Field.div_eq_mul_inv (f i) c)
  rw [h1, fsum_mul_const, ← Lean.Grind.Field.div_eq_mul_inv]

theorem fsum_le_fsum {n : Nat} {f g : Fin n → K} (h : ∀ i, f i ≤ g i) :
    fsum f ≤ fsum g := by
  induction n with
  | zero => simp only [fsum]; grind
  | succ n ih =>
    simp only [fsum]
    have h1 := ih (fun i => h i.castSucc)
    have h2 := h (Fin.last n)
    grind

theorem fsum_nonneg {n : Nat} {f : Fin n → K} (h : ∀ i, 0 ≤ f i) : 0 ≤ fsum f := by
  rw [← fsum_zero (K := K) n]
  exact fsum_le_fsum h

theorem kabs_fsum_le {n : Nat} (f : Fin n → K) :
    kabs (fsum f) ≤ fsum (fun i => kabs (f i)) := by
  induction n with
  | zero => simp only [fsum, kabs_zero]; grind
  | succ n ih =>
    simp only [fsum]
    have h1 := kabs_add_le (fsum (fun i : Fin n => f i.castSucc)) (f (Fin.last n))
    have h2 := ih (fun i => f i.castSucc)
    grind

theorem fsum_swap {m n : Nat} (f : Fin m → Fin n → K) :
    fsum (fun i => fsum (fun j => f i j)) = fsum (fun j => fsum (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [fsum]
    rw [fsum_zero]
  | succ m ih =>
    simp only [fsum]
    rw [ih (fun i j => f i.castSucc j)]
    rw [← fsum_add]

theorem fsum_single {n : Nat} (i₀ : Fin n) (f : Fin n → K) :
    fsum (fun i => if i = i₀ then f i else 0) = f i₀ := by
  induction n with
  | zero => exact Fin.elim0 i₀
  | succ n ih =>
    simp only [fsum]
    by_cases h : i₀ = Fin.last n
    · subst h
      have h0 : fsum (fun i : Fin n => if i.castSucc = Fin.last n then f i.castSucc else 0) = 0 := by
        rw [fsum_congr (g := fun _ : Fin n => (0 : K)) (fun i => by
          have hne : i.castSucc ≠ Fin.last n := by
            intro heq; have h1 := congrArg Fin.val heq; simp [Fin.last] at h1; omega
          simp [hne])]
        exact fsum_zero n
      rw [h0, my_if_pos rfl]; grind
    · have hlt : i₀.val < n := by
        have h1 := i₀.isLt; have h2 : i₀.val ≠ n := fun hv => h (Fin.ext hv); omega
      let j₀ : Fin n := ⟨i₀.val, hlt⟩
      have hcast : j₀.castSucc = i₀ := by
        apply Fin.ext; rfl
      have h1 : fsum (fun i : Fin n => if i.castSucc = i₀ then f i.castSucc else 0) =
                fsum (fun i : Fin n => if i = j₀ then f i.castSucc else 0) := by
        apply fsum_congr
        intro i
        have hiff : (i.castSucc = i₀) ↔ (i = j₀) := by
          constructor
          · intro heq
            have hv : i.castSucc.val = i₀.val := congrArg Fin.val heq
            exact Fin.ext hv
          · intro heq; subst heq; exact hcast
        by_cases hc : i = j₀
        · rw [my_if_pos (hiff.mpr hc), my_if_pos hc]
        · rw [my_if_neg (fun hh => hc (hiff.mp hh)), my_if_neg hc]
      rw [h1, ih j₀ (fun i => f i.castSucc)]
      have hne : Fin.last n ≠ i₀ := fun heq => h heq.symm
      rw [my_if_neg hne, hcast]; grind

theorem single_le_fsum {n : Nat} {f : Fin n → K} (h : ∀ i, 0 ≤ f i) (i₀ : Fin n) :
    f i₀ ≤ fsum f := by
  rw [← fsum_single i₀ f]
  apply fsum_le_fsum
  intro i
  split
  · grind
  · exact h i

theorem fsum_telescope {T : Nat} (g : Fin (T + 1) → K) :
    fsum (fun t : Fin T => g t.succ - g t.castSucc) =
    g (Fin.last T) - g ⟨0, Nat.zero_lt_succ T⟩ := by
  induction T with
  | zero =>
    simp only [fsum]
    have h : Fin.last 0 = ⟨0, Nat.zero_lt_succ 0⟩ := rfl
    rw [h]; grind
  | succ T ih =>
    simp only [fsum]
    have hsub := ih (fun s : Fin (T + 1) => g s.castSucc)
    have hstep : fsum (fun i : Fin T => g i.castSucc.succ - g i.castSucc.castSucc) =
                 fsum (fun i : Fin T => g i.succ.castSucc - g i.castSucc.castSucc) := by
      apply fsum_congr; intro i; rfl
    rw [hstep, hsub]
    have hzero : (⟨0, Nat.zero_lt_succ T⟩ : Fin (T + 1)).castSucc =
                 ⟨0, Nat.zero_lt_succ (T + 1)⟩ := rfl
    have hlastsucc : (Fin.last T).succ = Fin.last (T + 1) := rfl
    rw [hzero, hlastsucc]
    grind

/-- Algebraic Cauchy–Schwarz inequality for finite sums over any ordered field. -/
theorem fsum_cauchy_schwarz {n : Nat} (a b : Fin n → K) :
    (fsum (fun i => a i * b i)) * (fsum (fun i => a i * b i)) ≤
    (fsum (fun i => a i * a i)) * (fsum (fun i => b i * b i)) := by
  have hA : 0 ≤ fsum (fun i => a i * a i) := fsum_nonneg (fun i => sq_nonneg (a i))
  by_cases hA0 : fsum (fun i => a i * a i) = 0
  · have ha_zero : ∀ i, a i = 0 := by
      intro i
      have hle := single_le_fsum (f := fun j => a j * a j) (fun j => sq_nonneg (a j)) i
      have hsq : a i * a i = 0 := by
        have hnn := sq_nonneg (a i)
        grind
      by_cases h0 : a i = 0
      · exact h0
      · have hi := Lean.Grind.Field.mul_inv_cancel h0
        have h1 : (a i * a i) * (a i)⁻¹ = 0 := by rw [hsq]; grind
        have h2 : (a i * a i) * (a i)⁻¹ = a i * (a i * (a i)⁻¹) :=
          Lean.Grind.Semiring.mul_assoc _ _ _
        rw [h2, hi, Lean.Grind.Semiring.mul_one] at h1
        exact h1
    have hab0 : fsum (fun i => a i * b i) = 0 := by
      rw [← fsum_zero (K := K) n]
      apply fsum_congr; intro i; rw [ha_zero i]; grind
    rw [hab0, hA0]; grind
  · let A := fsum (fun i => a i * a i)
    let B := fsum (fun i => a i * b i)
    let C := fsum (fun i => b i * b i)
    have hnn : 0 ≤ fsum (fun i => (A * b i - B * a i) * (A * b i - B * a i)) :=
      fsum_nonneg (fun i => sq_nonneg _)
    have hexp : fsum (fun i => (A * b i - B * a i) * (A * b i - B * a i)) =
        A * A * C - 2 * A * B * B + B * B * A := by
      have h1 : (fun i => (A * b i - B * a i) * (A * b i - B * a i)) =
          (fun i => (A * A) * (b i * b i) - (2 * A * B) * (a i * b i) + (B * B) * (a i * a i)) := by
        funext i; grind
      rw [h1, fsum_add, fsum_sub, fsum_const_mul, fsum_const_mul, fsum_const_mul]
    have hsimp : A * (A * C - B * B) = fsum (fun i => (A * b i - B * a i) * (A * b i - B * a i)) := by
      rw [hexp]; grind
    have hprod : 0 ≤ A * (A * C - B * B) := by rw [hsimp]; exact hnn
    have hdiv := div_nonneg_of hprod (by grind : 0 ≤ A)
    have hcancel : A * (A * C - B * B) / A = A * C - B * B := by
      have hcomm : A * (A * C - B * B) = (A * C - B * B) * A := Lean.Grind.CommSemiring.mul_comm _ _
      rw [hcomm, mul_div_cancel_right hA0]
    rw [hcancel] at hdiv
    grind

end FiniteSums

section ProbabilityAndFiltration

variable {K : Type} [Lean.Grind.Field K] [LE K] [LT K]
  [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [Lean.Grind.OrderedRing K]

/-- Finite probability space over `Fin Ω` with weights in an ordered field `K`. -/
structure FinProb (Ω : Nat) (K : Type) [Lean.Grind.Field K] [LE K] where
  w : Fin Ω → K
  w_nonneg : ∀ ω, 0 ≤ w ω
  w_sum_one : fsum w = 1

/-- Expectation `E_μ[F]`. -/
def expVal {Ω : Nat} (μ : FinProb Ω K) (F : Fin Ω → K) : K :=
  fsum (fun ω => μ.w ω * F ω)

/-- Covariance `Cov_μ(F, G) = E_μ[(F - E F)(G - E G)]`. -/
def cov {Ω : Nat} (μ : FinProb Ω K) (F G : Fin Ω → K) : K :=
  expVal μ (fun ω => (F ω - expVal μ F) * (G ω - expVal μ G))

/-- Variance `Var_μ(F) = Cov_μ(F, F)`. -/
def var {Ω : Nat} (μ : FinProb Ω K) (F : Fin Ω → K) : K :=
  cov μ F F

theorem expVal_const {Ω : Nat} (μ : FinProb Ω K) (c : K) :
    expVal μ (fun _ => c) = c := by
  unfold expVal
  rw [fsum_mul_const, μ.w_sum_one]; grind

theorem expVal_add {Ω : Nat} (μ : FinProb Ω K) (F G : Fin Ω → K) :
    expVal μ (fun ω => F ω + G ω) = expVal μ F + expVal μ G := by
  unfold expVal
  have h : (fun ω => μ.w ω * (F ω + G ω)) = (fun ω => μ.w ω * F ω + μ.w ω * G ω) := by
    funext ω; grind
  rw [h, fsum_add]

theorem expVal_sub {Ω : Nat} (μ : FinProb Ω K) (F G : Fin Ω → K) :
    expVal μ (fun ω => F ω - G ω) = expVal μ F - expVal μ G := by
  unfold expVal
  have h : (fun ω => μ.w ω * (F ω - G ω)) = (fun ω => μ.w ω * F ω - μ.w ω * G ω) := by
    funext ω; grind
  rw [h, fsum_sub]

theorem expVal_const_mul {Ω : Nat} (μ : FinProb Ω K) (c : K) (F : Fin Ω → K) :
    expVal μ (fun ω => c * F ω) = c * expVal μ F := by
  unfold expVal
  have h : (fun ω => μ.w ω * (c * F ω)) = (fun ω => c * (μ.w ω * F ω)) := by
    funext ω; grind
  rw [h, fsum_const_mul]

theorem expVal_nonneg {Ω : Nat} (μ : FinProb Ω K) {F : Fin Ω → K} (h : ∀ ω, 0 ≤ F ω) :
    0 ≤ expVal μ F :=
  fsum_nonneg (fun ω => mul_nonneg_of (μ.w_nonneg ω) (h ω))

theorem expVal_le_expVal {Ω : Nat} (μ : FinProb Ω K) {F G : Fin Ω → K}
    (h : ∀ ω, F ω ≤ G ω) : expVal μ F ≤ expVal μ G :=
  fsum_le_fsum (fun ω => mul_le_mul_of_nonneg_left (h ω) (μ.w_nonneg ω))

theorem expVal_congr_support {Ω : Nat} (μ : FinProb Ω K) {F G : Fin Ω → K}
    (h : ∀ ω, 0 < μ.w ω → F ω = G ω) : expVal μ F = expVal μ G := by
  unfold expVal
  apply fsum_congr
  intro ω
  by_cases h0 : μ.w ω = 0
  · rw [h0]; grind
  · have hp : 0 < μ.w ω := by
      have hnn := μ.w_nonneg ω; grind
    rw [h ω hp]

/-- Total probability mass of the partition cell containing `ω`. -/
def cellMass {Ω : Nat} (μ : FinProb Ω K) (p : Fin Ω → Nat) (ω : Fin Ω) : K :=
  fsum (fun ω' => if p ω' = p ω then μ.w ω' else 0)

theorem cellMass_nonneg {Ω : Nat} (μ : FinProb Ω K) (p : Fin Ω → Nat) (ω : Fin Ω) :
    0 ≤ cellMass μ p ω := by
  unfold cellMass
  apply fsum_nonneg; intro ω'; split
  · exact μ.w_nonneg ω'
  · grind

theorem weight_le_cellMass {Ω : Nat} (μ : FinProb Ω K) (p : Fin Ω → Nat) (ω : Fin Ω) :
    μ.w ω ≤ cellMass μ p ω := by
  unfold cellMass
  have h := single_le_fsum (f := fun ω' => if p ω' = p ω then μ.w ω' else 0)
    (fun ω' => by split; exact μ.w_nonneg ω'; grind) ω
  simp only [↓reduceIte] at h
  exact h

theorem cellMass_pos_of_weight_pos {Ω : Nat} (μ : FinProb Ω K) (p : Fin Ω → Nat) {ω : Fin Ω}
    (hw : 0 < μ.w ω) : 0 < cellMass μ p ω := by
  have h := weight_le_cellMass μ p ω
  grind

theorem cellMass_congr {Ω : Nat} (μ : FinProb Ω K) (p : Fin Ω → Nat) {ω₁ ω₂ : Fin Ω}
    (heq : p ω₁ = p ω₂) : cellMass μ p ω₁ = cellMass μ p ω₂ := by
  unfold cellMass
  apply fsum_congr; intro ω'; rw [heq]

/-- Conditional expectation `E_μ[F | σ(p)]` for an arbitrary partition `p : Fin Ω → Nat`. -/
noncomputable def condExp {Ω : Nat} (μ : FinProb Ω K) (p : Fin Ω → Nat)
    (F : Fin Ω → K) (ω : Fin Ω) : K :=
  @ite K (cellMass μ p ω = 0) (Classical.propDecidable _) 0
    (fsum (fun ω' => if p ω' = p ω then μ.w ω' * F ω' else 0) / cellMass μ p ω)

theorem condExp_measurable {Ω : Nat} (μ : FinProb Ω K) (p : Fin Ω → Nat) (F : Fin Ω → K)
    {ω₁ ω₂ : Fin Ω} (heq : p ω₁ = p ω₂) :
    condExp μ p F ω₁ = condExp μ p F ω₂ := by
  unfold condExp
  have hm := cellMass_congr μ p heq
  by_cases h0 : cellMass μ p ω₁ = 0
  · rw [my_if_pos h0, my_if_pos (by rw [← hm]; exact h0)]
  · rw [my_if_neg h0, my_if_neg (by rw [← hm]; exact h0), hm]
    apply congrArg (· / cellMass μ p ω₂)
    apply fsum_congr; intro ω'; rw [heq]

/-- Theorem 1: Conditional expectation of a constant equals that constant on positive-mass cells. -/
theorem condExp_constant {Ω : Nat} (μ : FinProb Ω K) (p : Fin Ω → Nat) (c : K)
    {ω : Fin Ω} (hm : 0 < cellMass μ p ω) :
    condExp μ p (fun _ => c) ω = c := by
  unfold condExp
  have hne : cellMass μ p ω ≠ 0 := by grind
  rw [my_if_neg hne]
  have hsum : fsum (fun ω' => if p ω' = p ω then μ.w ω' * c else 0) =
      cellMass μ p ω * c := by
    unfold cellMass
    rw [← fsum_mul_const]
    apply fsum_congr; intro ω'; split
    · rfl
    · grind
  rw [hsum]
  have hcomm : cellMass μ p ω * c = c * cellMass μ p ω := Lean.Grind.CommSemiring.mul_comm _ _
  rw [hcomm, mul_div_cancel_right hne]

theorem condExp_add {Ω : Nat} (μ : FinProb Ω K) (p : Fin Ω → Nat) (F G : Fin Ω → K) (ω : Fin Ω) :
    condExp μ p (fun ω' => F ω' + G ω') ω = condExp μ p F ω + condExp μ p G ω := by
  unfold condExp
  split
  · grind
  · have h1 : fsum (fun ω' => if p ω' = p ω then μ.w ω' * (F ω' + G ω') else 0) =
        fsum (fun ω' => if p ω' = p ω then μ.w ω' * F ω' else 0) +
        fsum (fun ω' => if p ω' = p ω then μ.w ω' * G ω' else 0) := by
      rw [← fsum_add]
      apply fsum_congr; intro ω'; split <;> grind
    rw [h1, Lean.Grind.Field.div_eq_mul_inv, Lean.Grind.Field.div_eq_mul_inv,
        Lean.Grind.Field.div_eq_mul_inv]
    grind

theorem condExp_sub {Ω : Nat} (μ : FinProb Ω K) (p : Fin Ω → Nat) (F G : Fin Ω → K) (ω : Fin Ω) :
    condExp μ p (fun ω' => F ω' - G ω') ω = condExp μ p F ω - condExp μ p G ω := by
  unfold condExp
  split
  · grind
  · have h1 : fsum (fun ω' => if p ω' = p ω then μ.w ω' * (F ω' - G ω') else 0) =
        fsum (fun ω' => if p ω' = p ω then μ.w ω' * F ω' else 0) -
        fsum (fun ω' => if p ω' = p ω then μ.w ω' * G ω' else 0) := by
      rw [← fsum_sub]
      apply fsum_congr; intro ω'; split <;> grind
    rw [h1, Lean.Grind.Field.div_eq_mul_inv, Lean.Grind.Field.div_eq_mul_inv,
        Lean.Grind.Field.div_eq_mul_inv]
    grind

theorem condExp_const_mul {Ω : Nat} (μ : FinProb Ω K) (p : Fin Ω → Nat) (c : K)
    (F : Fin Ω → K) (ω : Fin Ω) :
    condExp μ p (fun ω' => c * F ω') ω = c * condExp μ p F ω := by
  unfold condExp
  split
  · grind
  · have h1 : fsum (fun ω' => if p ω' = p ω then μ.w ω' * (c * F ω') else 0) =
        c * fsum (fun ω' => if p ω' = p ω then μ.w ω' * F ω' else 0) := by
      rw [← fsum_const_mul]
      apply fsum_congr; intro ω'; split <;> grind
    rw [h1, Lean.Grind.Field.div_eq_mul_inv, Lean.Grind.Field.div_eq_mul_inv]
    grind

/-- Theorem 2: Exact `L²`-projection / pull-out orthogonality of conditional expectation. -/
theorem condExp_proj_orthog {Ω : Nat} (μ : FinProb Ω K) (p : Fin Ω → Nat)
    (H F : Fin Ω → K) (hH : ∀ ω₁ ω₂, p ω₁ = p ω₂ → H ω₁ = H ω₂) :
    expVal μ (fun ω => H ω * condExp μ p F ω) = expVal μ (fun ω => H ω * F ω) := by
  unfold expVal
  have hlhs : fsum (fun ω => μ.w ω * (H ω * condExp μ p F ω)) =
      fsum (fun ω => fsum (fun ω' =>
        if p ω' = p ω then
          @ite K (cellMass μ p ω = 0) (Classical.propDecidable _) 0
            (μ.w ω * H ω * (μ.w ω' * F ω') / cellMass μ p ω)
        else 0)) := by
    apply fsum_congr
    intro ω
    unfold condExp
    by_cases hm : cellMass μ p ω = 0
    · rw [my_if_pos hm]
      have h0 : fsum (fun ω' => if p ω' = p ω then
          @ite K (cellMass μ p ω = 0) (Classical.propDecidable _) 0
            (μ.w ω * H ω * (μ.w ω' * F ω') / cellMass μ p ω) else 0) = 0 := by
        rw [fsum_congr (g := fun _ : Fin Ω => (0 : K)) (fun ω' => by
          split
          · rfl
          · rfl)]
        exact fsum_zero Ω
      rw [h0]; grind
    · rw [my_if_neg hm]
      have hpull : μ.w ω * (H ω * (fsum (fun ω' => if p ω' = p ω then μ.w ω' * F ω' else 0) /
          cellMass μ p ω)) =
          (μ.w ω * H ω) * fsum (fun ω' => if p ω' = p ω then μ.w ω' * F ω' else 0) /
          cellMass μ p ω := by
        rw [Lean.Grind.Field.div_eq_mul_inv, Lean.Grind.Field.div_eq_mul_inv]; grind
      rw [hpull, ← fsum_const_mul, ← fsum_div_const]
      apply fsum_congr
      intro ω'
      by_cases hp : p ω' = p ω
      · simp only [hp, ↓reduceIte, hm]
      · simp only [hp, ↓reduceIte]
        rw [Lean.Grind.Field.div_eq_mul_inv]; grind
  rw [hlhs, fsum_swap]
  apply fsum_congr
  intro ω'
  by_cases hm' : cellMass μ p ω' = 0
  · have hw0 : μ.w ω' = 0 := by
      have h1 := μ.w_nonneg ω'
      have h2 := weight_le_cellMass μ p ω'
      grind
    rw [hw0]
    have h0 : fsum (fun ω => if p ω' = p ω then
        @ite K (cellMass μ p ω = 0) (Classical.propDecidable _) 0
          (μ.w ω * H ω * (0 * F ω') / cellMass μ p ω) else 0) = 0 := by
      rw [fsum_congr (g := fun _ : Fin Ω => (0 : K)) (fun ω => by
        split
        · split
          · rfl
          · rw [Lean.Grind.Field.div_eq_mul_inv]; grind
        · rfl)]
      exact fsum_zero Ω
    rw [h0]; grind
  · have hinner : fsum (fun ω => if p ω' = p ω then
        @ite K (cellMass μ p ω = 0) (Classical.propDecidable _) 0
          (μ.w ω * H ω * (μ.w ω' * F ω') / cellMass μ p ω) else 0) =
        (μ.w ω' * (H ω' * F ω')) * (fsum (fun ω => if p ω = p ω' then μ.w ω else 0)) /
        cellMass μ p ω' := by
      rw [← fsum_const_mul, ← fsum_div_const]
      apply fsum_congr
      intro ω
      by_cases hp : p ω' = p ω
      · have hp' : p ω = p ω' := hp.symm
        have hcm : cellMass μ p ω = cellMass μ p ω' := cellMass_congr μ p hp'
        have hHeq : H ω = H ω' := hH ω ω' hp'
        rw [my_if_pos hp, my_if_pos hp', my_if_neg (by rw [hcm]; exact hm'), hcm, hHeq]
        rw [Lean.Grind.Field.div_eq_mul_inv, Lean.Grind.Field.div_eq_mul_inv]; grind
      · have hp' : ¬(p ω = p ω') := fun h => hp h.symm
        rw [my_if_neg hp, my_if_neg hp']
        rw [Lean.Grind.Field.div_eq_mul_inv]; grind
    rw [hinner]
    change (μ.w ω' * (H ω' * F ω')) * cellMass μ p ω' / cellMass μ p ω' =
      μ.w ω' * (H ω' * F ω')
    exact mul_div_cancel_right hm'

/-- Theorem 3: Law of total expectation `E_μ[E_μ[F | σ(p)]] = E_μ[F]`. -/
theorem condExp_tower_expectation {Ω : Nat} (μ : FinProb Ω K) (p : Fin Ω → Nat)
    (F : Fin Ω → K) : expVal μ (condExp μ p F) = expVal μ F := by
  have h := condExp_proj_orthog μ p (fun _ => 1) F (fun _ _ _ => rfl)
  have h1 : (fun ω => (1 : K) * condExp μ p F ω) = condExp μ p F := by
    funext ω; grind
  have h2 : (fun ω => (1 : K) * F ω) = F := by
    funext ω; grind
  rw [h1, h2] at h
  exact h

/-- Theorem 4: Pull-out property `E_μ[H · F | σ(p)] = H · E_μ[F | σ(p)]` for `p`-measurable `H`. -/
theorem condExp_pull_out {Ω : Nat} (μ : FinProb Ω K) (p : Fin Ω → Nat)
    (H F : Fin Ω → K) (hH : ∀ ω₁ ω₂, p ω₁ = p ω₂ → H ω₁ = H ω₂) (ω : Fin Ω) :
    condExp μ p (fun ω' => H ω' * F ω') ω = H ω * condExp μ p F ω := by
  unfold condExp
  split
  · grind
  · have hsum : fsum (fun ω' => if p ω' = p ω then μ.w ω' * (H ω' * F ω') else 0) =
        H ω * fsum (fun ω' => if p ω' = p ω then μ.w ω' * F ω' else 0) := by
      rw [← fsum_const_mul]
      apply fsum_congr; intro ω'; split
      · rename_i hp; rw [hH ω' ω hp]; grind
      · grind
    rw [hsum, Lean.Grind.Field.div_eq_mul_inv, Lean.Grind.Field.div_eq_mul_inv]; grind

/-- Theorem 5: Nested tower property `E_μ[E_μ[F | σ(p₂)] | σ(p₁)] = E_μ[F | σ(p₁)]`
    whenever `p₂` refines `p₁`. -/
theorem condExp_refinement_tower {Ω : Nat} (μ : FinProb Ω K) (p₁ p₂ : Fin Ω → Nat)
    (href : ∀ ω₁ ω₂, p₂ ω₁ = p₂ ω₂ → p₁ ω₁ = p₁ ω₂)
    (F : Fin Ω → K) (ω : Fin Ω) :
    condExp μ p₁ (condExp μ p₂ F) ω = condExp μ p₁ F ω := by
  unfold condExp
  split
  · rfl
  · congr 1
    let H : Fin Ω → K := fun ω' => if p₁ ω' = p₁ ω then 1 else 0
    have hH : ∀ ω₁ ω₂, p₂ ω₁ = p₂ ω₂ → H ω₁ = H ω₂ := by
      intro ω₁ ω₂ h2
      dsimp [H]; rw [href ω₁ ω₂ h2]
    have horth := condExp_proj_orthog μ p₂ H F hH
    unfold expVal at horth
    have h1 : fsum (fun ω' => if p₁ ω' = p₁ ω then μ.w ω' * condExp μ p₂ F ω' else 0) =
        fsum (fun ω' => μ.w ω' * (H ω' * condExp μ p₂ F ω')) := by
      apply fsum_congr; intro ω'; dsimp [H]; split <;> grind
    have h2 : fsum (fun ω' => if p₁ ω' = p₁ ω then μ.w ω' * F ω' else 0) =
        fsum (fun ω' => μ.w ω' * (H ω' * F ω')) := by
      apply fsum_congr; intro ω'; dsimp [H]; split <;> grind
    change fsum (fun ω' => if p₁ ω' = p₁ ω then μ.w ω' * condExp μ p₂ F ω' else 0) =
      fsum (fun ω' => if p₁ ω' = p₁ ω then μ.w ω' * F ω' else 0)
    rw [h1, horth, ← h2]

/-- A finite `T`-step exposure filtration `F_0 ⊆ F_1 ⊆ … ⊆ F_T` on `Fin Ω`. -/
structure ExposureFiltration (Ω T : Nat) where
  cell : (t : Fin (T + 1)) → Fin Ω → Nat
  trivial_zero : ∀ ω₁ ω₂, cell ⟨0, Nat.zero_lt_succ T⟩ ω₁ = cell ⟨0, Nat.zero_lt_succ T⟩ ω₂
  discrete_last : ∀ ω₁ ω₂, cell (Fin.last T) ω₁ = cell (Fin.last T) ω₂ → ω₁ = ω₂
  refines : ∀ (t : Fin T) ω₁ ω₂,
    cell t.succ ω₁ = cell t.succ ω₂ → cell t.castSucc ω₁ = cell t.castSucc ω₂

theorem ExposureFiltration.refines_le {Ω T : Nat} (ℱ : ExposureFiltration Ω T) :
    ∀ {s t : Fin (T + 1)}, s.val ≤ t.val →
    ∀ ω₁ ω₂, ℱ.cell t ω₁ = ℱ.cell t ω₂ → ℱ.cell s ω₁ = ℱ.cell s ω₂ := by
  intro s t hst
  obtain ⟨sv, hsv⟩ := s
  obtain ⟨tv, htv⟩ := t
  dsimp at hst
  induction tv with
  | zero =>
    have hsv0 : sv = 0 := by omega
    subst hsv0; intro _ _ h; exact h
  | succ k ih =>
    by_cases hEq : sv = k + 1
    · subst hEq; intro _ _ h; exact h
    · have hle : sv ≤ k := by omega
      intro ω₁ ω₂ h
      have hstep := ℱ.refines ⟨k, by omega⟩ ω₁ ω₂ h
      exact ih (by omega) hle ω₁ ω₂ hstep

/-- Doob exposure martingale `M_t(F) = E_μ[F | F_t]`. -/
noncomputable def doobMart {Ω T : Nat} (μ : FinProb Ω K) (ℱ : ExposureFiltration Ω T)
    (F : Fin Ω → K) (t : Fin (T + 1)) : Fin Ω → K :=
  condExp μ (ℱ.cell t) F

/-- Doob martingale increment `Δ_t F = M_{t+1}(F) - M_t(F)` for `t ∈ {0, …, T-1}`. -/
noncomputable def doobInc {Ω T : Nat} (μ : FinProb Ω K) (ℱ : ExposureFiltration Ω T)
    (F : Fin Ω → K) (t : Fin T) (ω : Fin Ω) : K :=
  doobMart μ ℱ F t.succ ω - doobMart μ ℱ F t.castSucc ω

/-- Doob influence seminorm squared `σ_μ(F)² = ∑_{t=0}^{T-1} E_μ[(Δ_t F)²]`. -/
noncomputable def doobSeminormSq {Ω T : Nat} (μ : FinProb Ω K) (ℱ : ExposureFiltration Ω T)
    (F : Fin Ω → K) : K :=
  fsum (fun t : Fin T => expVal μ (fun ω => doobInc μ ℱ F t ω * doobInc μ ℱ F t ω))

theorem doobMart_zero {Ω T : Nat} (μ : FinProb Ω K) (ℱ : ExposureFiltration Ω T)
    (F : Fin Ω → K) (ω : Fin Ω) :
    doobMart μ ℱ F ⟨0, Nat.zero_lt_succ T⟩ ω = expVal μ F := by
  unfold doobMart condExp expVal
  have hm : cellMass μ (ℱ.cell ⟨0, Nat.zero_lt_succ T⟩) ω = 1 := by
    unfold cellMass
    rw [← μ.w_sum_one]
    apply fsum_congr; intro ω'
    rw [my_if_pos (ℱ.trivial_zero ω' ω)]
  have h10 : (1 : K) ≠ 0 := by
    have h := Lean.Grind.OrderedRing.zero_lt_one (R := K); grind
  rw [hm, my_if_neg h10]
  have hnum : fsum (fun ω' => if ℱ.cell ⟨0, Nat.zero_lt_succ T⟩ ω' =
      ℱ.cell ⟨0, Nat.zero_lt_succ T⟩ ω then μ.w ω' * F ω' else 0) =
      fsum (fun ω' => μ.w ω' * F ω') := by
    apply fsum_congr; intro ω'; rw [my_if_pos (ℱ.trivial_zero ω' ω)]
  rw [hnum, Lean.Grind.Field.div_eq_mul_inv]
  have hi : (1 : K)⁻¹ = 1 := by
    have := Lean.Grind.Field.mul_inv_cancel h10; grind
  rw [hi]; grind

theorem doobMart_last {Ω T : Nat} (μ : FinProb Ω K) (ℱ : ExposureFiltration Ω T)
    (F : Fin Ω → K) {ω : Fin Ω} (hw : 0 < μ.w ω) :
    doobMart μ ℱ F (Fin.last T) ω = F ω := by
  unfold doobMart condExp
  have hcm : cellMass μ (ℱ.cell (Fin.last T)) ω = μ.w ω := by
    unfold cellMass
    have h := fsum_single ω (fun ω' => μ.w ω')
    rw [← h]
    apply fsum_congr; intro ω'
    by_cases heq : ω' = ω
    · subst heq; simp
    · have hne : ℱ.cell (Fin.last T) ω' ≠ ℱ.cell (Fin.last T) ω :=
        fun hcell => heq (ℱ.discrete_last ω' ω hcell)
      simp [heq, hne]
  have hne0 : μ.w ω ≠ 0 := by grind
  rw [hcm, my_if_neg hne0]
  have hnum : fsum (fun ω' => if ℱ.cell (Fin.last T) ω' =
      ℱ.cell (Fin.last T) ω then μ.w ω' * F ω' else 0) = μ.w ω * F ω := by
    have h := fsum_single ω (fun ω' => μ.w ω' * F ω')
    rw [← h]
    apply fsum_congr; intro ω'
    by_cases heq : ω' = ω
    · subst heq; simp
    · have hne : ℱ.cell (Fin.last T) ω' ≠ ℱ.cell (Fin.last T) ω :=
        fun hcell => heq (ℱ.discrete_last ω' ω hcell)
      simp [heq, hne]
  rw [hnum]
  have hcomm : μ.w ω * F ω = F ω * μ.w ω := Lean.Grind.CommSemiring.mul_comm _ _
  rw [hcomm, mul_div_cancel_right hne0]

/-- Theorem 6: Doob increments have zero conditional mean `E_μ[Δ_t F | F_t] = 0`. -/
theorem doob_increment_zero_cond_mean {Ω T : Nat} (μ : FinProb Ω K)
    (ℱ : ExposureFiltration Ω T) (F : Fin Ω → K) (t : Fin T) (ω : Fin Ω) :
    condExp μ (ℱ.cell t.castSucc) (doobInc μ ℱ F t) ω = 0 := by
  unfold doobInc doobMart
  rw [condExp_sub]
  have ht1 := condExp_refinement_tower μ (ℱ.cell t.castSucc) (ℱ.cell t.succ) (ℱ.refines t) F ω
  have ht2 := condExp_refinement_tower μ (ℱ.cell t.castSucc) (ℱ.cell t.castSucc)
    (fun _ _ h => h) F ω
  rw [ht1, ht2]; grind

/-- Theorem 7: Exact Doob martingale telescoping `F(ω) - E_μ[F] = ∑_t Δ_t F(ω)` on support. -/
theorem doob_telescoping_identity {Ω T : Nat} (μ : FinProb Ω K)
    (ℱ : ExposureFiltration Ω T) (F : Fin Ω → K) {ω : Fin Ω} (hw : 0 < μ.w ω) :
    F ω - expVal μ F = fsum (fun t : Fin T => doobInc μ ℱ F t ω) := by
  unfold doobInc
  rw [fsum_telescope (fun t => doobMart μ ℱ F t ω)]
  rw [doobMart_last μ ℱ F hw, doobMart_zero μ ℱ F ω]

/-- Theorem 8: Exact orthogonality of distinct Doob increments `E_μ[Δ_s F · Δ_t G] = 0` (`s ≠ t`). -/
theorem doob_increment_orthogonality {Ω T : Nat} (μ : FinProb Ω K)
    (ℱ : ExposureFiltration Ω T) (F G : Fin Ω → K) {s t : Fin T} (hne : s ≠ t) :
    expVal μ (fun ω => doobInc μ ℱ F s ω * doobInc μ ℱ G t ω) = 0 := by
  suffices hlt : ∀ {a b : Fin T} (A B : Fin Ω → K), a.val < b.val →
      expVal μ (fun ω => doobInc μ ℱ A a ω * doobInc μ ℱ B b ω) = 0 by
    by_cases h : s.val < t.val
    · exact hlt F G h
    · have h' : t.val < s.val := by omega
      have hsym := hlt G F h'
      have hcomm : (fun ω => doobInc μ ℱ F s ω * doobInc μ ℱ G t ω) =
                   (fun ω => doobInc μ ℱ G t ω * doobInc μ ℱ F s ω) := by
        funext ω; exact Lean.Grind.CommSemiring.mul_comm _ _
      rw [hcomm]; exact hsym
  intro a b A B hab
  have hmeas : ∀ ω₁ ω₂, ℱ.cell b.castSucc ω₁ = ℱ.cell b.castSucc ω₂ →
      doobInc μ ℱ A a ω₁ = doobInc μ ℱ A a ω₂ := by
    intro ω₁ ω₂ hcell
    unfold doobInc doobMart
    have h1 := ℱ.refines_le (s := a.succ) (t := b.castSucc)
      (by simp only [Fin.val_succ, Fin.val_castSucc]; omega) ω₁ ω₂ hcell
    have h2 := ℱ.refines_le (s := a.castSucc) (t := b.castSucc)
      (by simp only [Fin.val_castSucc]; omega) ω₁ ω₂ hcell
    rw [condExp_measurable μ (ℱ.cell a.succ) A h1,
        condExp_measurable μ (ℱ.cell a.castSucc) A h2]
  have hproj := condExp_proj_orthog μ (ℱ.cell b.castSucc) (doobInc μ ℱ A a) (doobInc μ ℱ B b) hmeas
  rw [← hproj]
  have hzero : (fun ω => doobInc μ ℱ A a ω *
      condExp μ (ℱ.cell b.castSucc) (doobInc μ ℱ B b) ω) = (fun _ => 0) := by
    funext ω
    rw [doob_increment_zero_cond_mean μ ℱ B b ω]; grind
  rw [hzero, expVal_const]

/-- Theorem 9: Exact measure-independent Doob covariance identity
    `Cov_μ(F, G) = ∑_{t=0}^{T-1} E_μ[Δ_t F · Δ_t G]`. -/
theorem doob_exact_covariance_identity {Ω T : Nat} (μ : FinProb Ω K)
    (ℱ : ExposureFiltration Ω T) (F G : Fin Ω → K) :
    cov μ F G = fsum (fun t : Fin T => expVal μ (fun ω => doobInc μ ℱ F t ω * doobInc μ ℱ G t ω)) := by
  unfold cov
  have hrep : expVal μ (fun ω => (F ω - expVal μ F) * (G ω - expVal μ G)) =
      expVal μ (fun ω =>
        (fsum (fun s : Fin T => doobInc μ ℱ F s ω)) *
        (fsum (fun t : Fin T => doobInc μ ℱ G t ω))) := by
    apply expVal_congr_support
    intro ω hw
    rw [doob_telescoping_identity μ ℱ F hw, doob_telescoping_identity μ ℱ G hw]
  rw [hrep]
  have hexpand : expVal μ (fun ω =>
        (fsum (fun s : Fin T => doobInc μ ℱ F s ω)) *
        (fsum (fun t : Fin T => doobInc μ ℱ G t ω))) =
      fsum (fun s : Fin T => fsum (fun t : Fin T =>
        expVal μ (fun ω => doobInc μ ℱ F s ω * doobInc μ ℱ G t ω))) := by
    unfold expVal
    have h1 : fsum (fun ω => μ.w ω *
        (fsum (fun s : Fin T => doobInc μ ℱ F s ω) *
         fsum (fun t : Fin T => doobInc μ ℱ G t ω))) =
        fsum (fun ω => fsum (fun s : Fin T => fsum (fun t : Fin T =>
          μ.w ω * (doobInc μ ℱ F s ω * doobInc μ ℱ G t ω)))) := by
      apply fsum_congr; intro ω
      rw [← fsum_mul_const]
      have h2 : fsum (fun s : Fin T => doobInc μ ℱ F s ω *
          fsum (fun t : Fin T => doobInc μ ℱ G t ω)) =
          fsum (fun s : Fin T => fsum (fun t : Fin T =>
            doobInc μ ℱ F s ω * doobInc μ ℱ G t ω)) := by
        apply fsum_congr; intro s; rw [← fsum_const_mul]
      rw [h2, ← fsum_const_mul]
      apply fsum_congr; intro s; rw [← fsum_const_mul]
    rw [h1, fsum_swap]
    apply fsum_congr; intro s; rw [fsum_swap]
  rw [hexpand]
  apply fsum_congr
  intro s
  have hdiag : fsum (fun t : Fin T =>
      expVal μ (fun ω => doobInc μ ℱ F s ω * doobInc μ ℱ G t ω)) =
      fsum (fun t : Fin T => if t = s then
        expVal μ (fun ω => doobInc μ ℱ F s ω * doobInc μ ℱ G t ω) else 0) := by
    apply fsum_congr; intro t
    by_cases hts : t = s
    · simp [hts]
    · simp only [hts, ↓reduceIte]
      exact doob_increment_orthogonality μ ℱ F G (fun heq => hts heq.symm)
  rw [hdiag, fsum_single s]

/-- Theorem 10: Exact variance–quadratic-variation identity `Var_μ(F) = σ_μ(F)²`. -/
theorem doob_variance_quadvar_identity {Ω T : Nat} (μ : FinProb Ω K)
    (ℱ : ExposureFiltration Ω T) (F : Fin Ω → K) :
    var μ F = doobSeminormSq μ ℱ F :=
  doob_exact_covariance_identity μ ℱ F F

/-- Theorem 11: Measure-independent Cauchy–Schwarz covariance bound
    `Cov_μ(F, G)² ≤ σ_μ(F)² · σ_μ(G)²`. -/
theorem doob_covariance_cauchy_schwarz {Ω T : Nat} (μ : FinProb Ω K)
    (ℱ : ExposureFiltration Ω T) (F G : Fin Ω → K) :
    cov μ F G * cov μ F G ≤ doobSeminormSq μ ℱ F * doobSeminormSq μ ℱ G := by
  rw [doob_exact_covariance_identity μ ℱ F G]
  have hstep : ∀ t : Fin T,
      expVal μ (fun ω => doobInc μ ℱ F t ω * doobInc μ ℱ G t ω) *
      expVal μ (fun ω => doobInc μ ℱ F t ω * doobInc μ ℱ G t ω) ≤
      expVal μ (fun ω => doobInc μ ℱ F t ω * doobInc μ ℱ F t ω) *
      expVal μ (fun ω => doobInc μ ℱ G t ω * doobInc μ ℱ G t ω) := by
    intro t
    let X : Fin Ω → K := fun ω => doobInc μ ℱ F t ω
    let Y : Fin Ω → K := fun ω => doobInc μ ℱ G t ω
    let A := expVal μ (fun ω => X ω * X ω)
    let B := expVal μ (fun ω => X ω * Y ω)
    let C := expVal μ (fun ω => Y ω * Y ω)
    have hA : 0 ≤ A := expVal_nonneg μ (fun ω => sq_nonneg (X ω))
    by_cases hA0 : A = 0
    · have hX0 : ∀ ω, 0 < μ.w ω → X ω = 0 := by
        intro ω hw
        have hle := single_le_fsum (f := fun ω' => μ.w ω' * (X ω' * X ω'))
          (fun ω' => mul_nonneg_of (μ.w_nonneg ω') (sq_nonneg (X ω'))) ω
        have hnn : 0 ≤ μ.w ω * (X ω * X ω) := mul_nonneg_of (μ.w_nonneg ω) (sq_nonneg (X ω))
        have hA0' : fsum (fun ω' => μ.w ω' * (X ω' * X ω')) = 0 := hA0
        have hmul0 : μ.w ω * (X ω * X ω) = 0 := by grind
        have hsq0 : X ω * X ω = 0 := by
          have h1 := mul_div_cancel_right (a := X ω * X ω) (b := μ.w ω) (by grind)
          have hcomm : X ω * X ω * μ.w ω = μ.w ω * (X ω * X ω) :=
            Lean.Grind.CommSemiring.mul_comm _ _
          rw [hcomm, hmul0, Lean.Grind.Field.div_eq_mul_inv] at h1
          grind
        by_cases hx : X ω = 0
        · exact hx
        · have hi := Lean.Grind.Field.mul_inv_cancel hx
          have h1 : (X ω * X ω) * (X ω)⁻¹ = 0 := by rw [hsq0]; grind
          have h2 : (X ω * X ω) * (X ω)⁻¹ = X ω * (X ω * (X ω)⁻¹) :=
            Lean.Grind.Semiring.mul_assoc _ _ _
          rw [h2, hi, Lean.Grind.Semiring.mul_one] at h1; exact h1
      have hB0 : B = 0 := by
        show expVal μ (fun ω => X ω * Y ω) = 0
        have h0 : expVal μ (fun ω => X ω * Y ω) = expVal μ (fun _ => 0) := by
          apply expVal_congr_support; intro ω hw; rw [hX0 ω hw]; grind
        rw [h0, expVal_const]
      show B * B ≤ A * C
      rw [hB0, hA0]; grind
    · have hnn : 0 ≤ expVal μ (fun ω => (A * Y ω - B * X ω) * (A * Y ω - B * X ω)) :=
        expVal_nonneg μ (fun ω => sq_nonneg _)
      have hexp : expVal μ (fun ω => (A * Y ω - B * X ω) * (A * Y ω - B * X ω)) =
          A * A * C - 2 * A * B * B + B * B * A := by
        have h1 : (fun ω => (A * Y ω - B * X ω) * (A * Y ω - B * X ω)) =
            (fun ω => (A * A) * (Y ω * Y ω) - (2 * A * B) * (X ω * Y ω) + (B * B) * (X ω * X ω)) := by
          funext ω; grind
        rw [h1, expVal_add, expVal_sub, expVal_const_mul, expVal_const_mul, expVal_const_mul]
      have hprod : 0 ≤ A * (A * C - B * B) := by
        have : A * (A * C - B * B) = A * A * C - 2 * A * B * B + B * B * A := by grind
        rw [this, ← hexp]; exact hnn
      have hdiv := div_nonneg_of hprod (by grind : 0 ≤ A)
      have hcomm : A * (A * C - B * B) = (A * C - B * B) * A := Lean.Grind.CommSemiring.mul_comm _ _
      rw [hcomm, mul_div_cancel_right hA0] at hdiv
      show B * B ≤ A * C; grind
  let S_F := doobSeminormSq μ ℱ F
  let S_G := doobSeminormSq μ ℱ G
  let S_FG := fsum (fun t : Fin T => expVal μ (fun ω => doobInc μ ℱ F t ω * doobInc μ ℱ G t ω))
  have hSF : 0 ≤ S_F := fsum_nonneg (fun t => expVal_nonneg μ (fun ω => sq_nonneg _))
  by_cases hSF0 : S_F = 0
  · have hBt0 : ∀ t : Fin T,
        expVal μ (fun ω => doobInc μ ℱ F t ω * doobInc μ ℱ G t ω) = 0 := by
      intro t
      have hAt_le := single_le_fsum
        (f := fun s : Fin T => expVal μ (fun ω => doobInc μ ℱ F s ω * doobInc μ ℱ F s ω))
        (fun s => expVal_nonneg μ (fun ω => sq_nonneg _)) t
      have hAt_nn : 0 ≤ expVal μ (fun ω => doobInc μ ℱ F t ω * doobInc μ ℱ F t ω) :=
        expVal_nonneg μ (fun ω => sq_nonneg _)
      have hSF0' : fsum (fun s : Fin T => expVal μ (fun ω => doobInc μ ℱ F s ω * doobInc μ ℱ F s ω)) = 0 := hSF0
      have hAt0 : expVal μ (fun ω => doobInc μ ℱ F t ω * doobInc μ ℱ F t ω) = 0 := by grind
      have hst := hstep t
      rw [hAt0] at hst
      have hBsq0 : expVal μ (fun ω => doobInc μ ℱ F t ω * doobInc μ ℱ G t ω) *
          expVal μ (fun ω => doobInc μ ℱ F t ω * doobInc μ ℱ G t ω) = 0 := by
        have hnn := sq_nonneg (expVal μ (fun ω => doobInc μ ℱ F t ω * doobInc μ ℱ G t ω))
        grind
      by_cases hb0 : expVal μ (fun ω => doobInc μ ℱ F t ω * doobInc μ ℱ G t ω) = 0
      · exact hb0
      · have hi := Lean.Grind.Field.mul_inv_cancel hb0
        have h1 : (expVal μ (fun ω => doobInc μ ℱ F t ω * doobInc μ ℱ G t ω) *
            expVal μ (fun ω => doobInc μ ℱ F t ω * doobInc μ ℱ G t ω)) *
            (expVal μ (fun ω => doobInc μ ℱ F t ω * doobInc μ ℱ G t ω))⁻¹ = 0 := by
          rw [hBsq0]; grind
        have h2 := Lean.Grind.Semiring.mul_assoc
          (expVal μ (fun ω => doobInc μ ℱ F t ω * doobInc μ ℱ G t ω))
          (expVal μ (fun ω => doobInc μ ℱ F t ω * doobInc μ ℱ G t ω))
          (expVal μ (fun ω => doobInc μ ℱ F t ω * doobInc μ ℱ G t ω))⁻¹
        rw [h2, hi, Lean.Grind.Semiring.mul_one] at h1; exact h1
    have hSFG0 : S_FG = 0 := by
      unfold S_FG; rw [← fsum_zero (K := K) T]; exact fsum_congr hBt0
    show S_FG * S_FG ≤ S_F * S_G
    rw [hSFG0, hSF0]; grind
  · have hnn : 0 ≤ fsum (fun t : Fin T => expVal μ (fun ω =>
        (S_F * doobInc μ ℱ G t ω - S_FG * doobInc μ ℱ F t ω) *
        (S_F * doobInc μ ℱ G t ω - S_FG * doobInc μ ℱ F t ω))) :=
      fsum_nonneg (fun t => expVal_nonneg μ (fun ω => sq_nonneg _))
    have hexp : fsum (fun t : Fin T => expVal μ (fun ω =>
        (S_F * doobInc μ ℱ G t ω - S_FG * doobInc μ ℱ F t ω) *
        (S_F * doobInc μ ℱ G t ω - S_FG * doobInc μ ℱ F t ω))) =
        S_F * S_F * S_G - 2 * S_F * S_FG * S_FG + S_FG * S_FG * S_F := by
      have hterm : ∀ t : Fin T,
          expVal μ (fun ω =>
            (S_F * doobInc μ ℱ G t ω - S_FG * doobInc μ ℱ F t ω) *
            (S_F * doobInc μ ℱ G t ω - S_FG * doobInc μ ℱ F t ω)) =
          (S_F * S_F) * expVal μ (fun ω => doobInc μ ℱ G t ω * doobInc μ ℱ G t ω) -
          (2 * S_F * S_FG) * expVal μ (fun ω => doobInc μ ℱ F t ω * doobInc μ ℱ G t ω) +
          (S_FG * S_FG) * expVal μ (fun ω => doobInc μ ℱ F t ω * doobInc μ ℱ F t ω) := by
        intro t
        have h1 : (fun ω =>
            (S_F * doobInc μ ℱ G t ω - S_FG * doobInc μ ℱ F t ω) *
            (S_F * doobInc μ ℱ G t ω - S_FG * doobInc μ ℱ F t ω)) =
            (fun ω =>
              (S_F * S_F) * (doobInc μ ℱ G t ω * doobInc μ ℱ G t ω) -
              (2 * S_F * S_FG) * (doobInc μ ℱ F t ω * doobInc μ ℱ G t ω) +
              (S_FG * S_FG) * (doobInc μ ℱ F t ω * doobInc μ ℱ F t ω)) := by
          funext ω; grind
        rw [h1, expVal_add, expVal_sub, expVal_const_mul, expVal_const_mul, expVal_const_mul]
      rw [fsum_congr hterm, fsum_add, fsum_sub, fsum_const_mul, fsum_const_mul, fsum_const_mul]
      rfl
    have hprod : 0 ≤ S_F * (S_F * S_G - S_FG * S_FG) := by
      have : S_F * (S_F * S_G - S_FG * S_FG) =
          S_F * S_F * S_G - 2 * S_F * S_FG * S_FG + S_FG * S_FG * S_F := by grind
      rw [this, ← hexp]; exact hnn
    have hdiv := div_nonneg_of hprod hSF
    have hcomm : S_F * (S_F * S_G - S_FG * S_FG) = (S_F * S_G - S_FG * S_FG) * S_F :=
      Lean.Grind.CommSemiring.mul_comm _ _
    rw [hcomm, mul_div_cancel_right hSF0] at hdiv
    show S_FG * S_FG ≤ S_F * S_G; grind

/-- Theorem 12: Conditional Bhatia–Davis variance bound and Popoviciu consequence on any cell.
    If `m ≤ Y(ω') ≤ M` on the positive-mass `p`-cell of `ω`, then
    `E_μ[(Y - E[Y|p])² | p](ω) ≤ (M - E[Y|p](ω))(E[Y|p](ω) - m) ≤ (M - m)² / 4`. -/
theorem conditional_bhatia_davis_variance {Ω : Nat} (μ : FinProb Ω K) (p : Fin Ω → Nat)
    (Y : Fin Ω → K) (m M : K) (ω : Fin Ω) (hm : 0 < cellMass μ p ω)
    (hbounds : ∀ ω', p ω' = p ω → 0 < μ.w ω' → m ≤ Y ω' ∧ Y ω' ≤ M) :
    condExp μ p (fun ω' => (Y ω' - condExp μ p Y ω') * (Y ω' - condExp μ p Y ω')) ω ≤
      (M - condExp μ p Y ω) * (condExp μ p Y ω - m) ∧
    (M - condExp μ p Y ω) * (condExp μ p Y ω - m) ≤ (M - m) * (M - m) / 4 := by
  let μY := condExp μ p Y ω
  have h1 : condExp μ p (fun ω' => (Y ω' - condExp μ p Y ω') * (Y ω' - condExp μ p Y ω')) ω ≤
      (M - μY) * (μY - m) := by
    have hnonneg : 0 ≤ condExp μ p (fun ω' => (M - Y ω') * (Y ω' - m)) ω := by
      unfold condExp
      have hne : cellMass μ p ω ≠ 0 := by grind
      rw [my_if_neg hne]
      apply div_nonneg_of _ (by grind)
      apply fsum_nonneg
      intro ω'
      split
      · rename_i hp
        by_cases hw0 : μ.w ω' = 0
        · rw [hw0]; grind
        · have hwp : 0 < μ.w ω' := by have := μ.w_nonneg ω'; grind
          have hb := hbounds ω' hp hwp
          exact mul_nonneg_of (μ.w_nonneg ω') (mul_nonneg_of (by grind) (by grind))
      · grind
    have hid : ∀ ω', p ω' = p ω →
        (M - Y ω') * (Y ω' - m) =
        (M - μY) * (μY - m) - (Y ω' - μY) * (Y ω' - μY) +
        (M + m - 2 * μY) * (Y ω' - μY) := by
      intro ω' _; grind
    have hce_eq : condExp μ p (fun ω' => (M - Y ω') * (Y ω' - m)) ω =
        (M - μY) * (μY - m) -
        condExp μ p (fun ω' => (Y ω' - condExp μ p Y ω') * (Y ω' - condExp μ p Y ω')) ω := by
      have hcongr : condExp μ p (fun ω' => (M - Y ω') * (Y ω' - m)) ω =
          condExp μ p (fun ω' =>
            ((M - μY) * (μY - m) - (Y ω' - μY) * (Y ω' - μY)) +
            (M + m - 2 * μY) * (Y ω' - μY)) ω := by
        unfold condExp
        have hne : cellMass μ p ω ≠ 0 := by grind
        rw [my_if_neg hne, my_if_neg hne]
        congr 1; apply fsum_congr; intro ω'
        split
        · rename_i hp; dsimp only; rw [hid ω' hp]
        · rfl
      rw [hcongr, condExp_add, condExp_sub, condExp_constant μ p _ hm,
          condExp_const_mul, condExp_sub, condExp_constant μ p _ hm]
      have hvar_eq : condExp μ p (fun ω' => (Y ω' - μY) * (Y ω' - μY)) ω =
          condExp μ p (fun ω' => (Y ω' - condExp μ p Y ω') * (Y ω' - condExp μ p Y ω')) ω := by
        change @ite K (cellMass μ p ω = 0) (Classical.propDecidable _) 0
            (fsum (fun ω' => if p ω' = p ω then μ.w ω' * ((Y ω' - μY) * (Y ω' - μY)) else 0) / cellMass μ p ω) =
          @ite K (cellMass μ p ω = 0) (Classical.propDecidable _) 0
            (fsum (fun ω' => if p ω' = p ω then μ.w ω' * ((Y ω' - condExp μ p Y ω') * (Y ω' - condExp μ p Y ω')) else 0) / cellMass μ p ω)
        have hne : cellMass μ p ω ≠ 0 := by grind
        rw [my_if_neg hne, my_if_neg hne]
        congr 1; apply fsum_congr; intro ω'
        split
        · rename_i hp
          have hmeq : condExp μ p Y ω' = μY := condExp_measurable μ p Y hp
          rw [hmeq]
        · rfl
      rw [hvar_eq]
      show (M - μY) * (μY - m) -
          condExp μ p (fun ω' => (Y ω' - condExp μ p Y ω') * (Y ω' - condExp μ p Y ω')) ω +
          (M + m - 2 * μY) * (μY - μY) =
          (M - μY) * (μY - m) -
          condExp μ p (fun ω' => (Y ω' - condExp μ p Y ω') * (Y ω' - condExp μ p Y ω')) ω
      grind
    grind
  exact ⟨h1, bhatia_davis_alg m M μY⟩

/-- Conditional oscillation bound predicate for step `t` of filtration `ℱ`:
    within every `F_t`-cell, the conditional expectation `M_{t+1}(F)` varies by at most `δ`. -/
def IsCondOscBound {Ω T : Nat} (μ : FinProb Ω K) (ℱ : ExposureFiltration Ω T)
    (F : Fin Ω → K) (t : Fin T) (δ : K) : Prop :=
  0 ≤ δ ∧
  ∀ ω₁ ω₂, ℱ.cell t.castSucc ω₁ = ℱ.cell t.castSucc ω₂ →
    0 < μ.w ω₁ → 0 < μ.w ω₂ →
    kabs (doobMart μ ℱ F t.succ ω₁ - doobMart μ ℱ F t.succ ω₂) ≤ δ

/-- Theorem 13: Corrected measure-independent conditional-oscillation Doob increment inequality:
    for ANY probability measure `μ`, if `δ_t` bounds the conditional oscillation of `M_{t+1}(F)`
    given `F_t`, then `|Δ_t F(ω)| ≤ δ_t` on support, `E_μ[(Δ_t F)² | F_t] ≤ δ_t² / 4`,
    and `Var_μ(F) = σ_μ(F)² ≤ (1/4) ∑_t δ_t²`. -/
theorem conditional_oscillation_doob_bound {Ω T : Nat} (μ : FinProb Ω K)
    (ℱ : ExposureFiltration Ω T) (F : Fin Ω → K) (δ : Fin T → K)
    (hδ : ∀ t, IsCondOscBound μ ℱ F t (δ t)) :
    (∀ (t : Fin T) (ω : Fin Ω), 0 < μ.w ω → kabs (doobInc μ ℱ F t ω) ≤ δ t) ∧
    (∀ (t : Fin T) (ω : Fin Ω), 0 < μ.w ω →
      condExp μ (ℱ.cell t.castSucc) (fun ω' => doobInc μ ℱ F t ω' * doobInc μ ℱ F t ω') ω ≤
      δ t * δ t / 4) ∧
    var μ F ≤ fsum (fun t : Fin T => δ t * δ t) / 4 := by
  have hpoint : ∀ (t : Fin T) (ω : Fin Ω), 0 < μ.w ω → kabs (doobInc μ ℱ F t ω) ≤ δ t := by
    intro t ω hw
    have hm : 0 < cellMass μ (ℱ.cell t.castSucc) ω := cellMass_pos_of_weight_pos μ _ hw
    have htower : doobMart μ ℱ F t.castSucc ω =
        condExp μ (ℱ.cell t.castSucc) (doobMart μ ℱ F t.succ) ω :=
      (condExp_refinement_tower μ (ℱ.cell t.castSucc) (ℱ.cell t.succ) (ℱ.refines t) F ω).symm
    have hdiff : doobInc μ ℱ F t ω =
        condExp μ (ℱ.cell t.castSucc)
          (fun ω' => doobMart μ ℱ F t.succ ω - doobMart μ ℱ F t.succ ω') ω := by
      unfold doobInc
      rw [condExp_sub, condExp_constant μ _ _ hm, ← htower]
    rw [hdiff]
    unfold condExp
    have hne : cellMass μ (ℱ.cell t.castSucc) ω ≠ 0 := by grind
    rw [my_if_neg hne]
    rw [Lean.Grind.Field.div_eq_mul_inv, kabs_mul,
        kabs_of_nonneg (inv_nonneg_of (by grind : 0 ≤ cellMass μ (ℱ.cell t.castSucc) ω)),
        ← Lean.Grind.Field.div_eq_mul_inv, div_le_iff_of_pos hm]
    have htri := kabs_fsum_le (fun ω' => if ℱ.cell t.castSucc ω' = ℱ.cell t.castSucc ω then
      μ.w ω' * (doobMart μ ℱ F t.succ ω - doobMart μ ℱ F t.succ ω') else 0)
    have hbound : fsum (fun ω' => kabs (if ℱ.cell t.castSucc ω' = ℱ.cell t.castSucc ω then
        μ.w ω' * (doobMart μ ℱ F t.succ ω - doobMart μ ℱ F t.succ ω') else 0)) ≤
        δ t * cellMass μ (ℱ.cell t.castSucc) ω := by
      unfold cellMass
      rw [← fsum_const_mul]
      apply fsum_le_fsum
      intro ω'
      split
      · rename_i hcell
        rw [kabs_mul, kabs_of_nonneg (μ.w_nonneg ω')]
        by_cases hw' : μ.w ω' = 0
        · rw [hw']; grind
        · have hwp' : 0 < μ.w ω' := by have := μ.w_nonneg ω'; grind
          have hosc := (hδ t).2 ω ω' hcell.symm hw hwp'
          have hmul := mul_le_mul_of_nonneg_left hosc (μ.w_nonneg ω')
          grind
      · rw [kabs_zero]; grind
    grind
  have hcond : ∀ (t : Fin T) (ω : Fin Ω), 0 < μ.w ω →
      condExp μ (ℱ.cell t.castSucc) (fun ω' => doobInc μ ℱ F t ω' * doobInc μ ℱ F t ω') ω ≤
      δ t * δ t / 4 := by
    intro t ω hw
    have hm : 0 < cellMass μ (ℱ.cell t.castSucc) ω := cellMass_pos_of_weight_pos μ _ hw
    have hex_min : ∃ ω₀ : Fin Ω, ℱ.cell t.castSucc ω₀ = ℱ.cell t.castSucc ω ∧ 0 < μ.w ω₀ ∧
        ∀ ω', ℱ.cell t.castSucc ω' = ℱ.cell t.castSucc ω → 0 < μ.w ω' →
          doobMart μ ℱ F t.succ ω₀ ≤ doobMart μ ℱ F t.succ ω' := by
      have hmin_gen : ∀ (n : Nat) (P : Fin n → Prop) (g : Fin n → K),
          (∃ i, P i) → ∃ i₀, P i₀ ∧ ∀ j, P j → g i₀ ≤ g j := by
        intro n P g hex
        induction n with
        | zero => rcases hex with ⟨i, _⟩; exact Fin.elim0 i
        | succ n ih =>
          by_cases hprev : ∃ i : Fin n, P i.castSucc
          · rcases ih (fun i => P i.castSucc) (fun i => g i.castSucc) hprev with ⟨i₀, hPi₀, hle₀⟩
            by_cases hlast : P (Fin.last n)
            · rcases Std.IsLinearOrder.le_total (g i₀.castSucc) (g (Fin.last n)) with h | h
              · refine ⟨i₀.castSucc, hPi₀, fun j hPj => ?_⟩
                by_cases hj : j = Fin.last n
                · subst hj; exact h
                · have hjlt : j.val < n := by have h1 := j.isLt; have h2 : j.val ≠ n := fun hv => hj (Fin.ext hv); omega
                  have hcast : (⟨j.val, hjlt⟩ : Fin n).castSucc = j := Fin.ext rfl
                  have hle := hle₀ ⟨j.val, hjlt⟩ (by rw [hcast]; exact hPj)
                  rw [hcast] at hle; exact hle
              · refine ⟨Fin.last n, hlast, fun j hPj => ?_⟩
                by_cases hj : j = Fin.last n
                · subst hj; grind
                · have hjlt : j.val < n := by have h1 := j.isLt; have h2 : j.val ≠ n := fun hv => hj (Fin.ext hv); omega
                  have hcast : (⟨j.val, hjlt⟩ : Fin n).castSucc = j := Fin.ext rfl
                  have hle := hle₀ ⟨j.val, hjlt⟩ (by rw [hcast]; exact hPj)
                  rw [hcast] at hle; grind
            · refine ⟨i₀.castSucc, hPi₀, fun j hPj => ?_⟩
              by_cases hj : j = Fin.last n
              · subst hj; exact absurd hPj hlast
              · have hjlt : j.val < n := by have h1 := j.isLt; have h2 : j.val ≠ n := fun hv => hj (Fin.ext hv); omega
                have hcast : (⟨j.val, hjlt⟩ : Fin n).castSucc = j := Fin.ext rfl
                have hle := hle₀ ⟨j.val, hjlt⟩ (by rw [hcast]; exact hPj)
                rw [hcast] at hle; exact hle
          · refine ⟨Fin.last n, ?_, fun j hPj => ?_⟩
            · rcases hex with ⟨i, hPi⟩
              by_cases hi : i = Fin.last n
              · subst hi; exact hPi
              · have hilt : i.val < n := by have h1 := i.isLt; have h2 : i.val ≠ n := fun hv => hi (Fin.ext hv); omega
                have hcast : (⟨i.val, hilt⟩ : Fin n).castSucc = i := Fin.ext rfl
                exact absurd ⟨⟨i.val, hilt⟩, by rw [hcast]; exact hPi⟩ hprev
            · by_cases hj : j = Fin.last n
              · subst hj; grind
              · have hjlt : j.val < n := by have h1 := j.isLt; have h2 : j.val ≠ n := fun hv => hj (Fin.ext hv); omega
                have hcast : (⟨j.val, hjlt⟩ : Fin n).castSucc = j := Fin.ext rfl
                exact absurd ⟨⟨j.val, hjlt⟩, by rw [hcast]; exact hPj⟩ hprev
      have hres := hmin_gen Ω
        (fun ω' => ℱ.cell t.castSucc ω' = ℱ.cell t.castSucc ω ∧ 0 < μ.w ω')
        (doobMart μ ℱ F t.succ)
        ⟨ω, rfl, hw⟩
      rcases hres with ⟨ω₀, ⟨hc₀, hw₀⟩, hle₀⟩
      exact ⟨ω₀, hc₀, hw₀, fun ω' hc' hw' => hle₀ ω' ⟨hc', hw'⟩⟩
    rcases hex_min with ⟨ω₀, hc₀, hw₀, hle₀⟩
    let m := doobMart μ ℱ F t.succ ω₀
    let M := m + δ t
    have hbd := conditional_bhatia_davis_variance μ (ℱ.cell t.castSucc)
      (doobMart μ ℱ F t.succ) m M ω hm (by
        intro ω' hc' hw'
        constructor
        · exact hle₀ ω' hc' hw'
        · have hosc := (hδ t).2 ω' ω₀ (by rw [hc', hc₀]) hw' hw₀
          have hle := le_kabs (doobMart μ ℱ F t.succ ω' - m)
          grind)
    have hinc_eq : condExp μ (ℱ.cell t.castSucc)
        (fun ω' => doobInc μ ℱ F t ω' * doobInc μ ℱ F t ω') ω =
        condExp μ (ℱ.cell t.castSucc)
          (fun ω' => (doobMart μ ℱ F t.succ ω' -
            condExp μ (ℱ.cell t.castSucc) (doobMart μ ℱ F t.succ) ω') *
            (doobMart μ ℱ F t.succ ω' -
            condExp μ (ℱ.cell t.castSucc) (doobMart μ ℱ F t.succ) ω')) ω := by
      unfold doobInc
      congr 1; funext ω'
      have htw := condExp_refinement_tower μ (ℱ.cell t.castSucc) (ℱ.cell t.succ) (ℱ.refines t) F ω'
      change (doobMart μ ℱ F t.succ ω' - doobMart μ ℱ F t.castSucc ω') *
             (doobMart μ ℱ F t.succ ω' - doobMart μ ℱ F t.castSucc ω') =
             (doobMart μ ℱ F t.succ ω' - condExp μ (ℱ.cell t.castSucc) (doobMart μ ℱ F t.succ) ω') *
             (doobMart μ ℱ F t.succ ω' - condExp μ (ℱ.cell t.castSucc) (doobMart μ ℱ F t.succ) ω')
      have : doobMart μ ℱ F t.castSucc ω' =
          condExp μ (ℱ.cell t.castSucc) (doobMart μ ℱ F t.succ) ω' := htw.symm
      rw [this]
    rw [hinc_eq]
    have hMm : M - m = δ t := by dsimp [M]; grind
    have hcomb : condExp μ (ℱ.cell t.castSucc)
        (fun ω' => (doobMart μ ℱ F t.succ ω' -
          condExp μ (ℱ.cell t.castSucc) (doobMart μ ℱ F t.succ) ω') *
          (doobMart μ ℱ F t.succ ω' -
          condExp μ (ℱ.cell t.castSucc) (doobMart μ ℱ F t.succ) ω')) ω ≤
        (M - m) * (M - m) / 4 := by
      have h1 := hbd.1; have h2 := hbd.2; grind
    rw [hMm] at hcomb
    exact hcomb
  refine ⟨hpoint, hcond, ?_⟩
  rw [doob_variance_quadvar_identity μ ℱ F]
  unfold doobSeminormSq
  rw [← fsum_div_const]
  apply fsum_le_fsum
  intro t
  rw [← condExp_tower_expectation μ (ℱ.cell t.castSucc)]
  have hle : expVal μ (condExp μ (ℱ.cell t.castSucc)
      (fun ω => doobInc μ ℱ F t ω * doobInc μ ℱ F t ω)) ≤
      expVal μ (fun _ => δ t * δ t / 4) := by
    unfold expVal
    apply fsum_le_fsum
    intro ω
    by_cases hw0 : μ.w ω = 0
    · rw [hw0]; grind
    · have hwp : 0 < μ.w ω := by have := μ.w_nonneg ω; grind
      exact mul_le_mul_of_nonneg_left (hcond t ω hwp) (μ.w_nonneg ω)
  rw [expVal_const] at hle
  exact hle

end ProbabilityAndFiltration

end DoobGammaInfluence
