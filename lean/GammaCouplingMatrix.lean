import FiniteExposureMartingale

/-!
# Module 2: Total Variation Couplings, Marton–Samson–Paulín Γ-Matrix, Schur Bound, and Azuma–Hoeffding

Standalone zero-Mathlib Lean 4.36.0 formalization of:
- Total variation distance on finite spaces, Kantorovich–Rubinstein oscillation duality,
  and explicit constructive maximal couplings realizing `d_TV(p, q)`.
- Coordinate-wise Hamming telescoping on finite product spaces.
- The upper-triangular Marton–Samson–Paulín joint-suffix conditional-coupling matrix `Γ`,
  proving `osc̃_i(F) ≤ (Γ · c)_i`, `|Δ_i F| ≤ (Γ · c)_i`, and the exact `Γ`-amplified
  variance inequality `Var_μ(F) = σ_μ(F)² ≤ (1/4) ‖Γ · c‖₂²`.
- Purely algebraic (square-root-free) Schur test `‖A c‖₂² ≤ R · C · ‖c‖₂²` over arbitrary
  ordered fields, yielding the volume-uniform operator bound `σ_μ(F)² ≤ (1/4) R(Γ) C(Γ) ‖c‖₂²`.
- Exact `Γ`-amplified Azuma–Hoeffding MGF recursion and Chernoff tail bound.
-/

namespace DoobGammaInfluence

set_option linter.unusedSectionVars false

section TotalVariationAndCoupling

variable {K : Type} [Lean.Grind.Field K] [LE K] [LT K]
  [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [Lean.Grind.OrderedRing K]

/-- Total variation distance `d_TV(p, q) = (1/2) ∑_y |p(y) - q(y)|`. -/
noncomputable def tvDist {m : Nat} (p q : FinProb m K) : K :=
  fsum (fun y : Fin m => kabs (p.w y - q.w y)) / 2

/-- Positive part `x₊ = max(x, 0)`. -/
noncomputable def posPart (x : K) : K :=
  @ite K (0 ≤ x) (Classical.propDecidable _) x 0

/-- Minimum `min(a, b)`. -/
noncomputable def kmin (a b : K) : K :=
  @ite K (a ≤ b) (Classical.propDecidable _) a b

theorem posPart_nonneg (x : K) : 0 ≤ posPart x := by
  unfold posPart; split
  · assumption
  · grind

theorem posPart_sub_negPart (x : K) : posPart x - posPart (-x) = x := by
  unfold posPart
  rcases Std.IsLinearOrder.le_total 0 x with hx | hx
  · rw [my_if_pos hx]
    by_cases h0 : x = 0
    · subst h0; rw [my_if_pos (by grind)]; grind
    · rw [my_if_neg (by grind)]; grind
  · by_cases h0 : x = 0
    · subst h0; rw [my_if_pos (by grind), my_if_pos (by grind)]; grind
    · rw [my_if_neg (by grind), my_if_pos (by grind)]; grind

theorem posPart_add_negPart (x : K) : posPart x + posPart (-x) = kabs x := by
  unfold posPart kabs
  rcases Std.IsLinearOrder.le_total 0 x with hx | hx
  · rw [my_if_pos hx, my_if_pos hx]
    by_cases h0 : x = 0
    · subst h0; rw [my_if_pos (by grind)]; grind
    · rw [my_if_neg (by grind)]; grind
  · by_cases h0 : x = 0
    · subst h0; rw [my_if_pos (by grind), my_if_pos (by grind), my_if_pos (by grind)]; grind
    · rw [my_if_neg (by grind : ¬(0 ≤ x)), my_if_pos (by grind : 0 ≤ -x),
          my_if_neg (by grind : ¬(0 ≤ x))]; grind

theorem kmin_add_posPart_sub (a b : K) : kmin a b + posPart (a - b) = a := by
  unfold kmin posPart
  rcases Std.IsLinearOrder.le_total a b with h | h
  · rw [my_if_pos h]
    by_cases heq : a = b
    · subst heq; rw [my_if_pos (by grind)]; grind
    · rw [my_if_neg (by grind)]; grind
  · rw [my_if_pos (by grind : 0 ≤ a - b)]
    by_cases heq : a = b
    · subst heq; rw [my_if_pos (by grind)]; grind
    · rw [my_if_neg (by grind)]; grind

theorem kmin_comm (a b : K) : kmin a b = kmin b a := by
  unfold kmin
  rcases Std.IsLinearOrder.le_total a b with h | h
  · rw [my_if_pos h]
    by_cases heq : a = b
    · subst heq; rw [my_if_pos (by grind)]
    · rw [my_if_neg (by grind)]
  · rw [my_if_pos h]
    by_cases heq : a = b
    · subst heq; rw [my_if_pos (by grind)]
    · rw [my_if_neg (by grind)]

theorem kmin_nonneg {a b : K} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ kmin a b := by
  unfold kmin; split <;> assumption

theorem tvDist_eq_sum_posPart {m : Nat} (p q : FinProb m K) :
    tvDist p q = fsum (fun y => posPart (p.w y - q.w y)) := by
  have hdiff : fsum (fun y => posPart (p.w y - q.w y)) -
      fsum (fun y => posPart (q.w y - p.w y)) = 0 := by
    rw [← fsum_sub]
    have h1 : (fun y => posPart (p.w y - q.w y) - posPart (q.w y - p.w y)) =
              (fun y => p.w y - q.w y) := by
      funext y
      have hneg : q.w y - p.w y = -(p.w y - q.w y) := by grind
      rw [hneg, posPart_sub_negPart]
    rw [h1, fsum_sub, p.w_sum_one, q.w_sum_one]; grind
  have hsum : fsum (fun y => posPart (p.w y - q.w y)) +
      fsum (fun y => posPart (q.w y - p.w y)) =
      fsum (fun y => kabs (p.w y - q.w y)) := by
    rw [← fsum_add]
    apply fsum_congr; intro y
    have hneg : q.w y - p.w y = -(p.w y - q.w y) := by grind
    rw [hneg, posPart_add_negPart]
  unfold tvDist
  have h2 : fsum (fun y => kabs (p.w y - q.w y)) =
      fsum (fun y => posPart (p.w y - q.w y)) * 2 := by grind
  rw [h2, mul_div_cancel_right two_ne_zero]

/-- Theorem 14: Basic metric properties of total variation distance (`0 ≤ d_TV ≤ 1`, symmetry, triangle). -/
theorem tvDist_metric_props {m : Nat} (p q r : FinProb m K) :
    0 ≤ tvDist p q ∧ tvDist p q ≤ 1 ∧ tvDist p q = tvDist q p ∧
    tvDist p r ≤ tvDist p q + tvDist q r := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold tvDist
    exact div_nonneg_of (fsum_nonneg (fun y => kabs_nonneg _)) (by have := two_pos (K := K); grind)
  · rw [tvDist_eq_sum_posPart]
    have hle : fsum (fun y => posPart (p.w y - q.w y)) ≤ fsum p.w := by
      apply fsum_le_fsum; intro y
      unfold posPart; split
      · have := q.w_nonneg y; grind
      · exact p.w_nonneg y
    rw [p.w_sum_one] at hle; exact hle
  · unfold tvDist
    congr 1; apply fsum_congr; intro y; exact kabs_sub_comm _ _
  · unfold tvDist
    have hsum : fsum (fun y => kabs (p.w y - r.w y)) ≤
        fsum (fun y => kabs (p.w y - q.w y)) + fsum (fun y => kabs (q.w y - r.w y)) := by
      rw [← fsum_add]
      apply fsum_le_fsum; intro y
      have heq : p.w y - r.w y = (p.w y - q.w y) + (q.w y - r.w y) := by grind
      rw [heq]; exact kabs_add_le _ _
    have hdiv := div_le_div_of_nonneg_right (c := 2) hsum (by have := two_pos (K := K); grind)
    rw [Lean.Grind.Field.div_eq_mul_inv, Lean.Grind.Field.div_eq_mul_inv] at hdiv
    rw [Lean.Grind.Field.div_eq_mul_inv, Lean.Grind.Field.div_eq_mul_inv,
        Lean.Grind.Field.div_eq_mul_inv]
    grind

/-- Theorem 15: Kantorovich–Rubinstein oscillation duality on finite spaces:
    `|E_p[g] - E_q[g]| ≤ d_TV(p, q) · Δ` whenever `|g(u) - g(v)| ≤ Δ` for all `u, v`. -/
theorem tvDist_kantorovich_oscillation_bound {m : Nat} (p q : FinProb m K)
    (g : Fin m → K) (Δ : K) (_hΔ : 0 ≤ Δ)
    (hosc : ∀ u v : Fin m, kabs (g u - g v) ≤ Δ) :
    kabs (expVal p g - expVal q g) ≤ tvDist p q * Δ := by
  by_cases hm : m = 0
  · subst hm
    have h0 : fsum p.w = 0 := rfl
    have h1 := p.w_sum_one
    have h01 := Lean.Grind.OrderedRing.zero_lt_one (R := K)
    grind
  · let u₀ : Fin m := ⟨0, Nat.pos_of_ne_zero hm⟩
    -- Shift g by midpoint c = g u₀ + (M - m)/2? Even simpler:
    -- Let m₀ = min_u g u, M₀ = m₀ + Δ, c = m₀ + Δ/2, then |g y - c| ≤ Δ/2 for all y!
    have hex_min : ∃ y₀ : Fin m, ∀ y : Fin m, g y₀ ≤ g y := by
      have hgen : ∀ (n : Nat) (h : Fin n → K), 0 < n → ∃ i₀, ∀ j, h i₀ ≤ h j := by
        intro n h hn
        induction n with
        | zero => omega
        | succ n ih =>
          by_cases hn0 : n = 0
          · subst hn0
            refine ⟨⟨0, Nat.zero_lt_succ 0⟩, fun j => ?_⟩
            have hj : j = ⟨0, Nat.zero_lt_succ 0⟩ := Fin.ext (by omega)
            rw [hj]; grind
          · rcases ih (fun i => h i.castSucc) (Nat.pos_of_ne_zero hn0) with ⟨i₀, hle₀⟩
            rcases Std.IsLinearOrder.le_total (h i₀.castSucc) (h (Fin.last n)) with hle | hle
            · refine ⟨i₀.castSucc, fun j => ?_⟩
              by_cases hj : j = Fin.last n
              · subst hj; exact hle
              · have hjlt : j.val < n := by have h1 := j.isLt; have h2 : j.val ≠ n := fun hv => hj (Fin.ext hv); omega
                have hcast : (⟨j.val, hjlt⟩ : Fin n).castSucc = j := Fin.ext rfl
                have := hle₀ ⟨j.val, hjlt⟩; rw [hcast] at this; exact this
            · refine ⟨Fin.last n, fun j => ?_⟩
              by_cases hj : j = Fin.last n
              · subst hj; grind
              · have hjlt : j.val < n := by have h1 := j.isLt; have h2 : j.val ≠ n := fun hv => hj (Fin.ext hv); omega
                have hcast : (⟨j.val, hjlt⟩ : Fin n).castSucc = j := Fin.ext rfl
                have := hle₀ ⟨j.val, hjlt⟩; rw [hcast] at this; grind
      exact hgen m g (Nat.pos_of_ne_zero hm)
    rcases hex_min with ⟨y₀, hmin⟩
    let c : K := g y₀ + Δ / 2
    have hshift : expVal p g - expVal q g =
        fsum (fun y => (p.w y - q.w y) * (g y - c)) := by
      unfold expVal
      have h1 : fsum (fun y => (p.w y - q.w y) * (g y - c)) =
          fsum (fun y => p.w y * g y) - fsum (fun y => q.w y * g y) -
          c * (fsum p.w - fsum q.w) := by
        rw [← fsum_sub, ← fsum_sub, ← fsum_const_mul, ← fsum_sub]
        apply fsum_congr; intro y; grind
      rw [h1, p.w_sum_one, q.w_sum_one]; grind
    rw [hshift]
    have htri := kabs_fsum_le (fun y => (p.w y - q.w y) * (g y - c))
    have hbound : fsum (fun y => kabs ((p.w y - q.w y) * (g y - c))) ≤
        fsum (fun y => kabs (p.w y - q.w y) * (Δ / 2)) := by
      apply fsum_le_fsum; intro y
      rw [kabs_mul]
      apply mul_le_mul_of_nonneg_left _ (kabs_nonneg _)
      rw [kabs_le_iff]
      have hlo : g y₀ ≤ g y := hmin y
      have hhi : g y - g y₀ ≤ Δ := by
        have h1 := le_kabs (g y - g y₀)
        have h2 := hosc y y₀
        grind
      have h2 := two_pos (K := K)
      have hd : Δ / 2 + Δ / 2 = Δ := by
        rw [Lean.Grind.Field.div_eq_mul_inv]
        have h2inv : (2 : K) * 2⁻¹ = 1 := Lean.Grind.Field.mul_inv_cancel two_ne_zero
        grind
      dsimp [c]; grind
    rw [fsum_mul_const] at hbound
    have hrhs : fsum (fun y => kabs (p.w y - q.w y)) * (Δ / 2) = tvDist p q * Δ := by
      unfold tvDist
      rw [Lean.Grind.Field.div_eq_mul_inv, Lean.Grind.Field.div_eq_mul_inv]; grind
    grind

/-- Joint coupling `π` of two finite probability measures `p, q` on `Fin m`. -/
structure JointCoupling {m : Nat} (p q : FinProb m K) where
  π : Fin m → Fin m → K
  π_nonneg : ∀ u v, 0 ≤ π u v
  marg_left : ∀ u, fsum (fun v => π u v) = p.w u
  marg_right : ∀ v, fsum (fun u => π u v) = q.w v

/-- Disagreement probability `P_π(U ≠ V)` of a coupling `π`. -/
def couplingDisagree {m : Nat} {p q : FinProb m K} (c : JointCoupling p q) : K :=
  fsum (fun u => fsum (fun v => if u = v then 0 else c.π u v))

/-- Theorem 16: Constructive maximal coupling theorem: for any finite probability laws `p, q`,
    there exists a joint coupling `π ∈ Π(p, q)` realizing `P_π(U ≠ V) = d_TV(p, q)` exactly. -/
theorem maximal_coupling_exists {m : Nat} (p q : FinProb m K) :
    ∃ c : JointCoupling p q, couplingDisagree c = tvDist p q := by
  let D : K := tvDist p q
  have hD_pos_sum : fsum (fun u => posPart (p.w u - q.w u)) = D := (tvDist_eq_sum_posPart p q).symm
  have hD_neg_sum : fsum (fun v => posPart (q.w v - p.w v)) = D := by
    have hsym := (tvDist_metric_props p q p).2.2.1
    rw [← tvDist_eq_sum_posPart q p]; exact hsym.symm
  by_cases hD0 : D = 0
  · -- p = q everywhere: diagonal coupling π(u, v) = if u = v then p.w u else 0
    have hpq : ∀ u, p.w u = q.w u := by
      intro u
      have hle := single_le_fsum (f := fun y => kabs (p.w y - q.w y)) (fun y => kabs_nonneg _) u
      have hsum0 : fsum (fun y => kabs (p.w y - q.w y)) = 0 := by
        unfold D tvDist at hD0
        have hmul := congrArg (· * 2) hD0
        rw [div_mul_cancel_right two_ne_zero] at hmul; grind
      have habs0 : kabs (p.w u - q.w u) = 0 := by have := kabs_nonneg (p.w u - q.w u); grind
      have h1 := le_kabs (p.w u - q.w u)
      have h2 := neg_le_kabs (p.w u - q.w u)
      grind
    refine ⟨{
      π := fun u v => if u = v then p.w u else 0
      π_nonneg := fun u v => by split; exact p.w_nonneg u; grind
      marg_left := fun u => by
        have h := fsum_single u (fun _ => p.w u)
        have heq : fsum (fun v : Fin m => if u = v then p.w u else 0) =
            fsum (fun v : Fin m => if v = u then p.w u else 0) := by
          apply fsum_congr; intro v
          by_cases hvu : v = u
          · rw [hvu]
          · have huv : u ≠ v := fun heq => hvu heq.symm
            rw [my_if_neg huv, my_if_neg hvu]
        rw [heq]; exact h
      marg_right := fun v => by
        rw [← hpq v]
        have h := fsum_single v (fun u => p.w u)
        rw [← h]
    }, ?_⟩
    unfold couplingDisagree
    have h0 : fsum (fun u : Fin m => fsum (fun v : Fin m =>
        if u = v then (0 : K) else if u = v then p.w u else 0)) = 0 := by
      rw [fsum_congr (g := fun _ : Fin m => (0 : K)) (fun u => by
        rw [fsum_congr (g := fun _ : Fin m => (0 : K)) (fun v => by split <;> simp [*])]
        exact fsum_zero m)]
      exact fsum_zero m
    rw [h0]; exact hD0.symm
  · have hDpos : 0 < D := by
      have hnn := (tvDist_metric_props p q p).1; grind
    -- Standard maximal coupling: π(u, v) = (if u = v then min(p u, q u) else 0) + (p u - q u)_+ (q v - p v)_+ / D
    let πf : Fin m → Fin m → K := fun u v =>
      (if u = v then kmin (p.w u) (q.w u) else 0) +
      posPart (p.w u - q.w u) * posPart (q.w v - p.w v) / D
    have hdiag_zero : ∀ u, posPart (p.w u - q.w u) * posPart (q.w u - p.w u) = 0 := by
      intro u
      unfold posPart
      rcases Std.IsLinearOrder.le_total (p.w u) (q.w u) with h | h
      · by_cases heq : p.w u = q.w u
        · rw [heq, my_if_pos (by grind)]; grind
        · rw [my_if_neg (by grind)]; grind
      · by_cases heq : p.w u = q.w u
        · rw [heq, my_if_pos (by grind)]; grind
        · rw [my_if_neg (by grind : ¬(0 ≤ q.w u - p.w u))]; grind
    refine ⟨{
      π := πf
      π_nonneg := fun u v => by
        dsimp [πf]
        have h1 : 0 ≤ (if u = v then kmin (p.w u) (q.w u) else 0) := by
          split
          · exact kmin_nonneg (p.w_nonneg u) (q.w_nonneg u)
          · grind
        have h2 : 0 ≤ posPart (p.w u - q.w u) * posPart (q.w v - p.w v) / D :=
          div_nonneg_of (mul_nonneg_of (posPart_nonneg _) (posPart_nonneg _)) (by grind)
        grind
      marg_left := fun u => by
        dsimp [πf]
        rw [fsum_add]
        have h1 : fsum (fun v : Fin m => if u = v then kmin (p.w u) (q.w u) else 0) =
            kmin (p.w u) (q.w u) := by
          have hs := fsum_single u (fun _ => kmin (p.w u) (q.w u))
          have heq : fsum (fun v : Fin m => if u = v then kmin (p.w u) (q.w u) else 0) =
              fsum (fun v : Fin m => if v = u then kmin (p.w u) (q.w u) else 0) := by
            apply fsum_congr; intro v
            by_cases hvu : v = u
            · rw [hvu]
            · have huv : u ≠ v := fun heq => hvu heq.symm
              rw [my_if_neg huv, my_if_neg hvu]
          rw [heq]; exact hs
        have h2 : fsum (fun v : Fin m => posPart (p.w u - q.w u) * posPart (q.w v - p.w v) / D) =
            posPart (p.w u - q.w u) := by
          rw [fsum_div_const, fsum_const_mul, hD_neg_sum, mul_div_cancel_right hD0]
        rw [h1, h2, kmin_add_posPart_sub]
      marg_right := fun v => by
        dsimp [πf]
        rw [fsum_add]
        have h1 : fsum (fun u : Fin m => if u = v then kmin (p.w u) (q.w u) else 0) =
            kmin (p.w v) (q.w v) := fsum_single v (fun u => kmin (p.w u) (q.w u))
        have h2 : fsum (fun u : Fin m => posPart (p.w u - q.w u) * posPart (q.w v - p.w v) / D) =
            posPart (q.w v - p.w v) := by
          rw [fsum_div_const, fsum_mul_const, hD_pos_sum]
          have hcomm : D * posPart (q.w v - p.w v) = posPart (q.w v - p.w v) * D :=
            Lean.Grind.CommSemiring.mul_comm _ _
          rw [hcomm, mul_div_cancel_right hD0]
        rw [h1, h2, kmin_comm, kmin_add_posPart_sub]
    }, ?_⟩
    unfold couplingDisagree
    have hrewrite : fsum (fun u : Fin m => fsum (fun v : Fin m =>
        if u = v then (0 : K) else πf u v)) =
        fsum (fun u : Fin m => fsum (fun v : Fin m =>
          posPart (p.w u - q.w u) * posPart (q.w v - p.w v) / D)) := by
      apply fsum_congr; intro u; apply fsum_congr; intro v
      by_cases huv : u = v
      · subst huv
        rw [my_if_pos rfl, hdiag_zero u, Lean.Grind.Field.div_eq_mul_inv]; grind
      · rw [my_if_neg huv]; dsimp [πf]; rw [my_if_neg huv]; grind
    rw [hrewrite]
    have hcalc : fsum (fun u : Fin m => fsum (fun v : Fin m =>
        posPart (p.w u - q.w u) * posPart (q.w v - p.w v) / D)) = D := by
      have hinner : ∀ u : Fin m, fsum (fun v : Fin m =>
          posPart (p.w u - q.w u) * posPart (q.w v - p.w v) / D) = posPart (p.w u - q.w u) := by
        intro u
        rw [fsum_div_const, fsum_const_mul, hD_neg_sum, mul_div_cancel_right hD0]
      rw [fsum_congr hinner, hD_pos_sum]
    exact hcalc

end TotalVariationAndCoupling

section MartonSamsonGammaMatrix

variable {K : Type} [Lean.Grind.Field K] [LE K] [LT K]
  [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [Lean.Grind.OrderedRing K]

/-- Coordinate-wise Hamming-Lipschitz predicate: `|F(ω₁) - F(ω₂)| ≤ ∑_j c_j · 1{coord ω₁ j ≠ coord ω₂ j}`. -/
def IsHammingLipschitz {Ω n : Nat} (coord : Fin Ω → Fin n → Nat)
    (F : Fin Ω → K) (c : Fin n → K) : Prop :=
  (∀ j, 0 ≤ c j) ∧
  ∀ ω₁ ω₂ : Fin Ω,
    kabs (F ω₁ - F ω₂) ≤ fsum (fun j : Fin n => if coord ω₁ j = coord ω₂ j then 0 else c j)

/-- Theorem 17: Coordinate-by-coordinate Hamming telescoping on product spaces:
    if changing coordinate `j` alone changes `F` by at most `c_j`, then `F` is Hamming-Lipschitz
    with oscillation vector `c`. -/
theorem hamming_telescoping_oscillation {A n : Nat}
    (F : (Fin n → Fin A) → K) (c : Fin n → K) (_hc : ∀ j, 0 ≤ c j)
    (hcoord : ∀ (x y : Fin n → Fin A) (j : Fin n),
      (∀ k, k ≠ j → x k = y k) → kabs (F x - F y) ≤ c j) :
    ∀ x y : Fin n → Fin A,
      kabs (F x - F y) ≤ fsum (fun j : Fin n => if x j = y j then 0 else c j) := by
  intro x y
  -- Hybrid configuration interpolating from x to y across the first k coordinates
  let hybrid (k : Nat) : Fin n → Fin A := fun j => if j.val < k then y j else x j
  have hhyb_step : ∀ k : Fin n,
      kabs (F (hybrid k.val) - F (hybrid (k.val + 1))) ≤
      (if x k = y k then 0 else c k) := by
    intro k
    by_cases hxy : x k = y k
    · rw [my_if_pos hxy]
      have heq : hybrid k.val = hybrid (k.val + 1) := by
        funext j; dsimp [hybrid]
        by_cases hj : j.val < k.val
        · have hj' : j.val < k.val + 1 := by omega
          simp [hj, hj']
        · by_cases hjeq : j.val = k.val
          · have hjk : j = k := Fin.ext hjeq
            subst hjk
            have hj' : j.val < j.val + 1 := by omega
            simp [hj, hj', hxy]
          · have hj' : ¬(j.val < k.val + 1) := by omega
            simp [hj, hj']
      rw [heq]; have : F (hybrid (k.val + 1)) - F (hybrid (k.val + 1)) = 0 := by grind
      rw [this, kabs_zero]; grind
    · rw [my_if_neg hxy]
      apply hcoord (hybrid k.val) (hybrid (k.val + 1)) k
      intro j hjk
      dsimp [hybrid]
      have hne : j.val ≠ k.val := fun hv => hjk (Fin.ext hv)
      by_cases hj : j.val < k.val
      · have hj' : j.val < k.val + 1 := by omega
        simp [hj, hj']
      · have hj' : ¬(j.val < k.val + 1) := by omega
        simp [hj, hj']
  have htel : F (hybrid 0) - F (hybrid n) =
      fsum (fun k : Fin n => F (hybrid k.val) - F (hybrid (k.val + 1))) := by
    have h := fsum_telescope (T := n) (fun t : Fin (n + 1) => -F (hybrid t.val))
    have h1 : fsum (fun k : Fin n => (-F (hybrid k.succ.val)) - (-F (hybrid k.castSucc.val))) =
        fsum (fun k : Fin n => F (hybrid k.val) - F (hybrid (k.val + 1))) := by
      apply fsum_congr; intro k
      simp only [Fin.val_succ, Fin.val_castSucc]; grind
    rw [h1] at h
    have hlast : (Fin.last n).val = n := rfl
    have hzero : (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)).val = 0 := rfl
    rw [hlast, hzero] at h
    grind
  have h0 : hybrid 0 = x := by
    funext j; simp [hybrid]
  have hn : hybrid n = y := by
    funext j; simp [hybrid, j.isLt]
  rw [h0, hn] at htel
  rw [htel]
  have htri := kabs_fsum_le (fun k : Fin n => F (hybrid k.val) - F (hybrid (k.val + 1)))
  have hle := fsum_le_fsum hhyb_step
  grind

/-- Theorem 18: Coupling expectation bound for Hamming-Lipschitz observables:
    for ANY joint coupling `π ∈ Π(p, q)` and Hamming-Lipschitz `F` with vector `c`,
    `|E_p[F] - E_q[F]| ≤ ∑_j c_j · P_π(coord_j(U) ≠ coord_j(V))`. -/
theorem coupling_expectation_hamming_bound {Ω n : Nat}
    (p q : FinProb Ω K) (π : JointCoupling p q)
    (coord : Fin Ω → Fin n → Nat) (F : Fin Ω → K) (c : Fin n → K)
    (hF : IsHammingLipschitz coord F c) :
    kabs (expVal p F - expVal q F) ≤
      fsum (fun j : Fin n => c j *
        fsum (fun u => fsum (fun v => if coord u j = coord v j then 0 else π.π u v))) := by
  have hdiff : expVal p F - expVal q F =
      fsum (fun u => fsum (fun v => π.π u v * (F u - F v))) := by
    unfold expVal
    have h1 : fsum (fun u => fsum (fun v => π.π u v * (F u - F v))) =
        fsum (fun u => fsum (fun v => π.π u v * F u)) -
        fsum (fun u => fsum (fun v => π.π u v * F v)) := by
      rw [← fsum_sub]
      apply fsum_congr; intro u; rw [← fsum_sub]
      apply fsum_congr; intro v; grind
    rw [h1]
    have hL : fsum (fun u => fsum (fun v => π.π u v * F u)) = fsum (fun u => p.w u * F u) := by
      apply fsum_congr; intro u; rw [fsum_mul_const, π.marg_left u]
    have hR : fsum (fun u => fsum (fun v => π.π u v * F v)) = fsum (fun v => q.w v * F v) := by
      rw [fsum_swap]
      apply fsum_congr; intro v; rw [fsum_mul_const, π.marg_right v]
    rw [hL, hR]
  rw [hdiff]
  have htri1 := kabs_fsum_le (fun u => fsum (fun v => π.π u v * (F u - F v)))
  have htri2 : fsum (fun u => kabs (fsum (fun v => π.π u v * (F u - F v)))) ≤
      fsum (fun u => fsum (fun v => π.π u v * kabs (F u - F v))) := by
    apply fsum_le_fsum; intro u
    have h := kabs_fsum_le (fun v => π.π u v * (F u - F v))
    have heq : fsum (fun v => kabs (π.π u v * (F u - F v))) =
        fsum (fun v => π.π u v * kabs (F u - F v)) := by
      apply fsum_congr; intro v; rw [kabs_mul, kabs_of_nonneg (π.π_nonneg u v)]
    grind
  have hlip : fsum (fun u => fsum (fun v => π.π u v * kabs (F u - F v))) ≤
      fsum (fun u => fsum (fun v => π.π u v *
        fsum (fun j : Fin n => if coord u j = coord v j then 0 else c j))) := by
    apply fsum_le_fsum; intro u; apply fsum_le_fsum; intro v
    exact mul_le_mul_of_nonneg_left (hF.2 u v) (π.π_nonneg u v)
  have hswap : fsum (fun u => fsum (fun v => π.π u v *
        fsum (fun j : Fin n => if coord u j = coord v j then 0 else c j))) =
      fsum (fun j : Fin n => c j *
        fsum (fun u => fsum (fun v => if coord u j = coord v j then 0 else π.π u v))) := by
    have h1 : fsum (fun u => fsum (fun v => π.π u v *
          fsum (fun j : Fin n => if coord u j = coord v j then 0 else c j))) =
        fsum (fun u => fsum (fun v => fsum (fun j : Fin n =>
          if coord u j = coord v j then 0 else π.π u v * c j))) := by
      apply fsum_congr; intro u; apply fsum_congr; intro v
      rw [← fsum_const_mul]; apply fsum_congr; intro j; split <;> grind
    rw [h1]
    have h2 : fsum (fun u => fsum (fun v => fsum (fun j : Fin n =>
          if coord u j = coord v j then 0 else π.π u v * c j))) =
        fsum (fun u => fsum (fun j : Fin n => fsum (fun v =>
          if coord u j = coord v j then 0 else π.π u v * c j))) := by
      apply fsum_congr; intro u; exact fsum_swap _
    rw [h2, fsum_swap]
    apply fsum_congr; intro j
    rw [← fsum_const_mul]
    apply fsum_congr; intro u
    rw [← fsum_const_mul]
    apply fsum_congr; intro v; split <;> grind
  grind

/-- Conditional law `μ(· | cell p = cell p ω)` as a `FinProb Ω K` whenever `cellMass μ p ω > 0`. -/
noncomputable def condProb {Ω : Nat} (μ : FinProb Ω K) (p : Fin Ω → Nat)
    (ω : Fin Ω) (hm : 0 < cellMass μ p ω) : FinProb Ω K where
  w := fun ω' => if p ω' = p ω then μ.w ω' / cellMass μ p ω else 0
  w_nonneg := fun ω' => by
    split
    · exact div_nonneg_of (μ.w_nonneg ω') (by grind)
    · grind
  w_sum_one := by
    have h1 : fsum (fun ω' => if p ω' = p ω then μ.w ω' / cellMass μ p ω else 0) =
        cellMass μ p ω / cellMass μ p ω := by
      unfold cellMass
      rw [← fsum_div_const]
      apply fsum_congr; intro ω'; split
      · rfl
      · rw [Lean.Grind.Field.div_eq_mul_inv]; grind
    rw [h1, div_self_eq_one (by grind)]

theorem expVal_condProb_eq_condExp {Ω : Nat} (μ : FinProb Ω K) (p : Fin Ω → Nat)
    (F : Fin Ω → K) (ω : Fin Ω) (hm : 0 < cellMass μ p ω) :
    expVal (condProb μ p ω hm) F = condExp μ p F ω := by
  unfold expVal condProb condExp
  have hne : cellMass μ p ω ≠ 0 := by grind
  rw [my_if_neg hne, ← fsum_div_const]
  apply fsum_congr; intro ω'
  dsimp only
  by_cases hp : p ω' = p ω
  · rw [my_if_pos hp, my_if_pos hp, Lean.Grind.Field.div_eq_mul_inv, Lean.Grind.Field.div_eq_mul_inv]
    grind
  · rw [my_if_neg hp, my_if_neg hp, Lean.Grind.Field.div_eq_mul_inv]; grind

/-- Upper-triangular Marton–Samson–Paulín joint-suffix conditional-coupling matrix `Γ`:
    for every exposure step `i` and every pair of support states `ω₁, ω₂` sharing the
    prefix `ℱ_i`, there exists a joint coupling `π` of `μ(· | ℱ_{i+1}(ω₁))` and
    `μ(· | ℱ_{i+1}(ω₂))` whose coordinate-`j` disagreement probability is at most `Γ i j`
    (with `Γ i j = 0` for `j < i`). -/
structure GammaCouplingMatrix {Ω n : Nat} (μ : FinProb Ω K)
    (coord : Fin Ω → Fin n → Nat) (ℱ : ExposureFiltration Ω n) where
  Γ : Fin n → Fin n → K
  Γ_nonneg : ∀ i j, 0 ≤ Γ i j
  upper_tri : ∀ i j : Fin n, j.val < i.val → Γ i j = 0
  coupling_bound : ∀ (i : Fin n) (ω₁ ω₂ : Fin Ω)
    (_hcell : ℱ.cell i.castSucc ω₁ = ℱ.cell i.castSucc ω₂)
    (hw₁ : 0 < μ.w ω₁) (hw₂ : 0 < μ.w ω₂),
    ∃ π : JointCoupling
      (condProb μ (ℱ.cell i.succ) ω₁ (cellMass_pos_of_weight_pos μ _ hw₁))
      (condProb μ (ℱ.cell i.succ) ω₂ (cellMass_pos_of_weight_pos μ _ hw₂)),
      ∀ j : Fin n,
        fsum (fun u => fsum (fun v => if coord u j = coord v j then 0 else π.π u v)) ≤ Γ i j

/-- Matrix-vector product `(Γ · c)_i = ∑_j Γ_{ij} c_j`. -/
def matVec {n : Nat} (Γ : Fin n → Fin n → K) (c : Fin n → K) (i : Fin n) : K :=
  fsum (fun j : Fin n => Γ i j * c j)

/-- Squared `ℓ²`-norm `‖v‖₂² = ∑_i v_i²`. -/
def l2NormSq {n : Nat} (v : Fin n → K) : K :=
  fsum (fun i : Fin n => v i * v i)

/-- Theorem 19: Exact Marton–Samson–Paulín conditional-oscillation bound:
    `osc̃_i(F) ≤ (Γ · c)_i = ∑_{j ≥ i} Γ_{ij} c_j`. -/
theorem marton_samson_conditional_osc_bound {Ω n : Nat} (μ : FinProb Ω K)
    (coord : Fin Ω → Fin n → Nat) (ℱ : ExposureFiltration Ω n)
    (G : GammaCouplingMatrix μ coord ℱ) (F : Fin Ω → K) (c : Fin n → K)
    (hF : IsHammingLipschitz coord F c) (i : Fin n) :
    IsCondOscBound μ ℱ F i (matVec G.Γ c i) := by
  constructor
  · exact fsum_nonneg (fun j => mul_nonneg_of (G.Γ_nonneg i j) (hF.1 j))
  · intro ω₁ ω₂ hcell hw₁ hw₂
    rcases G.coupling_bound i ω₁ ω₂ hcell hw₁ hw₂ with ⟨π, hπ⟩
    have h1 := expVal_condProb_eq_condExp μ (ℱ.cell i.succ) F ω₁ (cellMass_pos_of_weight_pos μ _ hw₁)
    have h2 := expVal_condProb_eq_condExp μ (ℱ.cell i.succ) F ω₂ (cellMass_pos_of_weight_pos μ _ hw₂)
    unfold doobMart
    rw [← h1, ← h2]
    have hcb := coupling_expectation_hamming_bound _ _ π coord F c hF
    have hle : fsum (fun j : Fin n => c j *
        fsum (fun u => fsum (fun v => if coord u j = coord v j then 0 else π.π u v))) ≤
        matVec G.Γ c i := by
      unfold matVec
      apply fsum_le_fsum; intro j
      have hmul := mul_le_mul_of_nonneg_left (hπ j) (hF.1 j)
      have hcomm : c j * G.Γ i j = G.Γ i j * c j := Lean.Grind.CommSemiring.mul_comm _ _
      grind
    grind

/-- Theorem 20: Exact `Γ`-matrix pointwise Doob increment bound `|Δ_i F(ω)| ≤ (Γ · c)_i`. -/
theorem marton_samson_doob_increment_bound {Ω n : Nat} (μ : FinProb Ω K)
    (coord : Fin Ω → Fin n → Nat) (ℱ : ExposureFiltration Ω n)
    (G : GammaCouplingMatrix μ coord ℱ) (F : Fin Ω → K) (c : Fin n → K)
    (hF : IsHammingLipschitz coord F c) (i : Fin n) (ω : Fin Ω) (hw : 0 < μ.w ω) :
    kabs (doobInc μ ℱ F i ω) ≤ matVec G.Γ c i :=
  (conditional_oscillation_doob_bound μ ℱ F (matVec G.Γ c)
    (marton_samson_conditional_osc_bound μ coord ℱ G F c hF)).1 i ω hw

/-- Theorem 21: Exact `Γ`-amplified variance and quadratic-variation inequality:
    `Var_μ(F) = σ_μ(F)² ≤ (1/4) ‖Γ · c‖₂²`. -/
theorem gamma_amplified_variance_bound {Ω n : Nat} (μ : FinProb Ω K)
    (coord : Fin Ω → Fin n → Nat) (ℱ : ExposureFiltration Ω n)
    (G : GammaCouplingMatrix μ coord ℱ) (F : Fin Ω → K) (c : Fin n → K)
    (hF : IsHammingLipschitz coord F c) :
    var μ F ≤ l2NormSq (matVec G.Γ c) / 4 ∧
    doobSeminormSq μ ℱ F ≤ l2NormSq (matVec G.Γ c) / 4 := by
  have h := (conditional_oscillation_doob_bound μ ℱ F (matVec G.Γ c)
    (marton_samson_conditional_osc_bound μ coord ℱ G F c hF)).2.2
  refine ⟨h, ?_⟩
  rw [← doob_variance_quadvar_identity μ ℱ F]
  exact h

/-- Theorem 22: Purely algebraic (square-root-free) Schur test over any ordered field:
    if `A_{ij} ≥ 0`, row sums `≤ R`, and column sums `≤ C`, then `‖A c‖₂² ≤ R · C · ‖c‖₂²`. -/
theorem schur_test_l2_bound {n : Nat} (A : Fin n → Fin n → K) (c : Fin n → K)
    (R C : K) (hA : ∀ i j, 0 ≤ A i j)
    (hR : ∀ i, fsum (fun j => A i j) ≤ R)
    (hC : ∀ j, fsum (fun i => A i j) ≤ C) :
    l2NormSq (matVec A c) ≤ R * C * l2NormSq c := by
  by_cases hn : n = 0
  · subst hn
    unfold l2NormSq fsum; grind
  · have hR_nn : 0 ≤ R := by
      have h0 := fsum_nonneg (fun j : Fin n => hA ⟨0, Nat.pos_of_ne_zero hn⟩ j)
      have h1 := hR ⟨0, Nat.pos_of_ne_zero hn⟩
      grind
    -- Purely algebraic weighted Cauchy-Schwarz per row (zero square roots!):
    -- (∑_j A_{ij} c_j)² ≤ (∑_j A_{ij}) (∑_j A_{ij} c_j²)
    -- Proof: 2 * ((∑_j A_{ij})(∑_k A_{ik} c_k²) - (∑_j A_{ij} c_j)²)
    --      = ∑_j ∑_k A_{ij} A_{ik} (c_j - c_k)² ≥ 0!
    have hrow : ∀ i : Fin n,
        matVec A c i * matVec A c i ≤
        fsum (fun j => A i j) * fsum (fun j => A i j * (c j * c j)) := by
      intro i
      have hnn : 0 ≤ fsum (fun j => fsum (fun k =>
          A i j * A i k * ((c j - c k) * (c j - c k)))) :=
        fsum_nonneg (fun j => fsum_nonneg (fun k =>
          mul_nonneg_of (mul_nonneg_of (hA i j) (hA i k)) (sq_nonneg _)))
      have hexp : fsum (fun j => fsum (fun k =>
            A i j * A i k * ((c j - c k) * (c j - c k)))) =
          2 * (fsum (fun j => A i j) * fsum (fun j => A i j * (c j * c j)) -
               matVec A c i * matVec A c i) := by
        have h1 : fsum (fun j => fsum (fun k =>
              A i j * A i k * ((c j - c k) * (c j - c k)))) =
            fsum (fun j => fsum (fun k =>
              A i j * (c j * c j) * A i k -
              2 * (A i j * c j) * (A i k * c k) +
              A i j * (A i k * (c k * c k)))) := by
          apply fsum_congr; intro j; apply fsum_congr; intro k; grind
        rw [h1]
        have hsplit : ∀ j : Fin n,
            fsum (fun k =>
              A i j * (c j * c j) * A i k -
              2 * (A i j * c j) * (A i k * c k) +
              A i j * (A i k * (c k * c k))) =
            (A i j * (c j * c j)) * fsum (fun k => A i k) -
            (2 * (A i j * c j)) * matVec A c i +
            A i j * fsum (fun k => A i k * (c k * c k)) := by
          intro j
          rw [fsum_add, fsum_sub, fsum_const_mul, fsum_const_mul, fsum_const_mul]
          rfl
        rw [fsum_congr hsplit, fsum_add, fsum_sub,
            fsum_mul_const, fsum_mul_const, fsum_mul_const, fsum_const_mul]
        unfold matVec; grind
      have h2pos := two_pos (K := K)
      grind
    have hstep1 : l2NormSq (matVec A c) ≤
        R * fsum (fun i => fsum (fun j => A i j * (c j * c j))) := by
      unfold l2NormSq
      rw [← fsum_const_mul]
      apply fsum_le_fsum; intro i
      have hr1 := hrow i
      have hr2 : fsum (fun j => A i j) * fsum (fun j => A i j * (c j * c j)) ≤
          R * fsum (fun j => A i j * (c j * c j)) :=
        mul_le_mul_of_nonneg_right (hR i)
          (fsum_nonneg (fun j => mul_nonneg_of (hA i j) (sq_nonneg (c j))))
      grind
    rw [fsum_swap] at hstep1
    have hstep2 : fsum (fun j => fsum (fun i => A i j * (c j * c j))) ≤
        C * l2NormSq c := by
      unfold l2NormSq
      rw [← fsum_const_mul]
      apply fsum_le_fsum; intro j
      rw [fsum_mul_const]
      have hmul := mul_le_mul_of_nonneg_right (hC j) (sq_nonneg (c j))
      exact hmul
    have hcomb := mul_le_mul_of_nonneg_left hstep2 hR_nn
    grind

/-- Theorem 23: Volume-uniform `Γ`-matrix Schur variance bound:
    `Var_μ(F) = σ_μ(F)² ≤ (1/4) R(Γ) · C(Γ) · ∑_j c_j²`. -/
theorem gamma_schur_variance_bound {Ω n : Nat} (μ : FinProb Ω K)
    (coord : Fin Ω → Fin n → Nat) (ℱ : ExposureFiltration Ω n)
    (G : GammaCouplingMatrix μ coord ℱ) (F : Fin Ω → K) (c : Fin n → K)
    (hF : IsHammingLipschitz coord F c) (R C : K)
    (hR : ∀ i, fsum (fun j => G.Γ i j) ≤ R)
    (hC : ∀ j, fsum (fun i => G.Γ i j) ≤ C) :
    var μ F ≤ R * C * l2NormSq c / 4 := by
  have hv := (gamma_amplified_variance_bound μ coord ℱ G F c hF).1
  have hs := schur_test_l2_bound G.Γ c R C G.Γ_nonneg hR hC
  have hdiv := div_le_div_of_nonneg_right (c := 4) hs (by have := four_pos (K := K); grind)
  grind

/-- Identity matrix `I_n`. -/
def idMat (n : Nat) : Fin n → Fin n → K :=
  fun i j => if i = j then 1 else 0

/-- Theorem 24: Product-measure collapse: when `Γ = I_n`, `‖I_n · c‖₂² = ‖c‖₂²`,
    recovering the classical independent bounded-differences variance inequality
    `Var_μ(F) ≤ (1/4) ∑_j c_j²`. -/
theorem gamma_product_collapse {Ω n : Nat} (μ : FinProb Ω K)
    (coord : Fin Ω → Fin n → Nat) (ℱ : ExposureFiltration Ω n)
    (G : GammaCouplingMatrix μ coord ℱ) (hId : G.Γ = idMat n)
    (F : Fin Ω → K) (c : Fin n → K) (hF : IsHammingLipschitz coord F c) :
    l2NormSq (matVec G.Γ c) = l2NormSq c ∧ var μ F ≤ l2NormSq c / 4 := by
  have hmv : ∀ i : Fin n, matVec G.Γ c i = c i := by
    intro i
    unfold matVec
    rw [hId]; unfold idMat
    have h1 : fsum (fun j : Fin n => (if i = j then (1 : K) else 0) * c j) =
        fsum (fun j : Fin n => if j = i then c j else 0) := by
      apply fsum_congr; intro j
      by_cases hji : j = i
      · subst hji; rw [my_if_pos rfl, my_if_pos rfl]; grind
      · have hij : i ≠ j := fun h => hji h.symm
        rw [my_if_neg hij, my_if_neg hji]; grind
    rw [h1, fsum_single i c]
  have hnorm : l2NormSq (matVec G.Γ c) = l2NormSq c := by
    unfold l2NormSq; apply fsum_congr; intro i; rw [hmv i]
  refine ⟨hnorm, ?_⟩
  have hv := (gamma_amplified_variance_bound μ coord ℱ G F c hF).1
  rw [hnorm] at hv; exact hv

/-- Theorem 25: Entrywise monotonicity of `‖Γ · c‖₂²` for nonnegative matrices and vectors. -/
theorem gamma_entrywise_monotone_l2 {n : Nat} (Γ₁ Γ₂ : Fin n → Fin n → K) (c : Fin n → K)
    (h1 : ∀ i j, 0 ≤ Γ₁ i j) (hle : ∀ i j, Γ₁ i j ≤ Γ₂ i j) (hc : ∀ j, 0 ≤ c j) :
    l2NormSq (matVec Γ₁ c) ≤ l2NormSq (matVec Γ₂ c) := by
  unfold l2NormSq
  apply fsum_le_fsum; intro i
  have hmv1 : 0 ≤ matVec Γ₁ c i := fsum_nonneg (fun j => mul_nonneg_of (h1 i j) (hc j))
  have hmv_le : matVec Γ₁ c i ≤ matVec Γ₂ c i :=
    fsum_le_fsum (fun j => mul_le_mul_of_nonneg_right (hle i j) (hc j))
  have hmv2 : 0 ≤ matVec Γ₂ c i := by grind
  have h1' := mul_le_mul_of_nonneg_left hmv_le hmv1
  have h2' := mul_le_mul_of_nonneg_right hmv_le hmv2
  grind

/-- Abstract exponential-type function over an ordered field `K` satisfying the
    multiplicative functional equation and Hoeffding's single-step conditional MGF lemma. -/
structure SubGaussianExp (K : Type) [Lean.Grind.Field K] [LE K] [LT K]
    [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [Lean.Grind.OrderedRing K] where
  e : K → K
  e_zero : e 0 = 1
  e_add : ∀ x y, e (x + y) = e x * e y
  e_pos : ∀ x, 0 < e x
  e_mono : ∀ {x y}, x ≤ y → e x ≤ e y
  hoeffding_step : ∀ {Ω : Nat} (μ : FinProb Ω K) (p : Fin Ω → Nat)
    (Δ : Fin Ω → K) (δ lam : K) (ω : Fin Ω),
    0 < μ.w ω →
    condExp μ p Δ ω = 0 →
    (∀ ω₁ ω₂, p ω₁ = p ω₂ → 0 < μ.w ω₁ → 0 < μ.w ω₂ → kabs (Δ ω₁ - Δ ω₂) ≤ δ) →
    condExp μ p (fun ω' => e (lam * Δ ω')) ω ≤ e (lam * lam * (δ * δ) / 8)

/-- Theorem 26: Exact `Γ`-amplified discrete Azuma–Hoeffding MGF bound:
    `E_μ[exp(λ (F - E_μ F))] ≤ exp((λ² / 8) ‖Γ · c‖₂²)`. -/
theorem azuma_hoeffding_gamma_mgf {Ω n : Nat} (E : SubGaussianExp K)
    (μ : FinProb Ω K) (coord : Fin Ω → Fin n → Nat) (ℱ : ExposureFiltration Ω n)
    (G : GammaCouplingMatrix μ coord ℱ) (F : Fin Ω → K) (c : Fin n → K)
    (hF : IsHammingLipschitz coord F c) (lam : K) :
    expVal μ (fun ω => E.e (lam * (F ω - expVal μ F))) ≤
    E.e (lam * lam * l2NormSq (matVec G.Γ c) / 8) := by
  let δ : Fin n → K := matVec G.Γ c
  have hδ : ∀ i : Fin n, IsCondOscBound μ ℱ F i (δ i) :=
    marton_samson_conditional_osc_bound μ coord ℱ G F c hF
  -- Induct on prefix length k ≤ n:
  -- S_k(ω) = M_k(ω) - M_0(ω), V_k = ∑_{i < k} δ_i²
  have hind : ∀ (k : Nat) (hk : k ≤ n),
      expVal μ (fun ω => E.e (lam * (doobMart μ ℱ F ⟨k, Nat.lt_succ_of_le hk⟩ ω - expVal μ F))) ≤
      E.e (lam * lam * fsum (fun i : Fin k =>
        δ ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩ * δ ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩) / 8) := by
    intro k
    induction k with
    | zero =>
      intro _
      have hL : expVal μ (fun ω => E.e (lam * (doobMart μ ℱ F ⟨0, Nat.zero_lt_succ n⟩ ω - expVal μ F))) =
          1 := by
        have hcongr : (fun ω => E.e (lam * (doobMart μ ℱ F ⟨0, Nat.zero_lt_succ n⟩ ω - expVal μ F))) =
            (fun _ => (1 : K)) := by
          funext ω
          rw [doobMart_zero μ ℱ F ω]
          have h0 : lam * (expVal μ F - expVal μ F) = 0 := by grind
          rw [h0, E.e_zero]
        rw [hcongr, expVal_const]
      have hR : E.e (lam * lam * fsum (fun i : Fin 0 =>
          δ ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.zero_le n)⟩ *
          δ ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.zero_le n)⟩) / 8) = 1 := by
        have h0 : lam * lam * (0 : K) / 8 = 0 := by
          rw [Lean.Grind.Field.div_eq_mul_inv]; grind
        simp only [fsum]; rw [h0, E.e_zero]
      rw [hL, hR]; grind
    | succ k ih =>
      intro hk
      let idx : Fin n := ⟨k, hk⟩
      have hsplit : ∀ ω, E.e (lam * (doobMart μ ℱ F ⟨k + 1, Nat.lt_succ_of_le hk⟩ ω - expVal μ F)) =
          E.e (lam * (doobMart μ ℱ F idx.castSucc ω - expVal μ F)) *
          E.e (lam * doobInc μ ℱ F idx ω) := by
        intro ω
        have hadd : lam * (doobMart μ ℱ F ⟨k + 1, Nat.lt_succ_of_le hk⟩ ω - expVal μ F) =
            lam * (doobMart μ ℱ F idx.castSucc ω - expVal μ F) +
            lam * doobInc μ ℱ F idx ω := by
          unfold doobInc
          have hs : idx.succ = ⟨k + 1, Nat.lt_succ_of_le hk⟩ := Fin.ext rfl
          rw [hs]; grind
        rw [hadd, E.e_add]
      have htower := condExp_tower_expectation μ (ℱ.cell idx.castSucc)
        (fun ω => E.e (lam * (doobMart μ ℱ F ⟨k + 1, Nat.lt_succ_of_le hk⟩ ω - expVal μ F)))
      rw [← htower]
      have hpull : ∀ ω, condExp μ (ℱ.cell idx.castSucc)
          (fun ω' => E.e (lam * (doobMart μ ℱ F ⟨k + 1, Nat.lt_succ_of_le hk⟩ ω' - expVal μ F))) ω =
          E.e (lam * (doobMart μ ℱ F idx.castSucc ω - expVal μ F)) *
          condExp μ (ℱ.cell idx.castSucc) (fun ω' => E.e (lam * doobInc μ ℱ F idx ω')) ω := by
        intro ω
        have hcongr : (fun ω' => E.e (lam * (doobMart μ ℱ F ⟨k + 1, Nat.lt_succ_of_le hk⟩ ω' - expVal μ F))) =
            (fun ω' => E.e (lam * (doobMart μ ℱ F idx.castSucc ω' - expVal μ F)) *
                       E.e (lam * doobInc μ ℱ F idx ω')) := funext hsplit
        rw [hcongr]
        exact condExp_pull_out μ (ℱ.cell idx.castSucc) _ _ (fun ω₁ ω₂ hcell => by
          unfold doobMart; rw [condExp_measurable μ _ F hcell]) ω
      have hstep_le : expVal μ (condExp μ (ℱ.cell idx.castSucc)
          (fun ω' => E.e (lam * (doobMart μ ℱ F ⟨k + 1, Nat.lt_succ_of_le hk⟩ ω' - expVal μ F)))) ≤
          E.e (lam * lam * (δ idx * δ idx) / 8) *
          expVal μ (fun ω => E.e (lam * (doobMart μ ℱ F idx.castSucc ω - expVal μ F))) := by
        rw [← expVal_const_mul]
        unfold expVal
        apply fsum_le_fsum; intro ω
        by_cases hw0 : μ.w ω = 0
        · rw [hw0]; grind
        · have hwp : 0 < μ.w ω := by have := μ.w_nonneg ω; grind
          apply mul_le_mul_of_nonneg_left _ (μ.w_nonneg ω)
          have hpw := hpull ω
          have hhoef := E.hoeffding_step μ (ℱ.cell idx.castSucc) (doobInc μ ℱ F idx)
            (δ idx) lam ω hwp (doob_increment_zero_cond_mean μ ℱ F idx ω) (by
              intro ω₁ ω₂ hcell hw₁ hw₂
              unfold doobInc
              have hm_eq : doobMart μ ℱ F idx.castSucc ω₁ = doobMart μ ℱ F idx.castSucc ω₂ :=
                condExp_measurable μ _ F hcell
              have hdiff : doobMart μ ℱ F idx.succ ω₁ - doobMart μ ℱ F idx.castSucc ω₁ -
                  (doobMart μ ℱ F idx.succ ω₂ - doobMart μ ℱ F idx.castSucc ω₂) =
                  doobMart μ ℱ F idx.succ ω₁ - doobMart μ ℱ F idx.succ ω₂ := by
                rw [hm_eq]; grind
              rw [hdiff]
              exact (hδ idx).2 ω₁ ω₂ hcell hw₁ hw₂)
          have hpos := E.e_pos (lam * (doobMart μ ℱ F idx.castSucc ω - expVal μ F))
          have hmul := mul_le_mul_of_nonneg_left hhoef
            (by grind : 0 ≤ E.e (lam * (doobMart μ ℱ F idx.castSucc ω - expVal μ F)))
          show condExp μ (ℱ.cell idx.castSucc)
              (fun ω' => E.e (lam * (doobMart μ ℱ F ⟨k + 1, Nat.lt_succ_of_le hk⟩ ω' - expVal μ F))) ω ≤
              E.e (lam * lam * (δ idx * δ idx) / 8) *
              E.e (lam * (doobMart μ ℱ F idx.castSucc ω - expVal μ F))
          rw [hpw]
          have hcomm : E.e (lam * (doobMart μ ℱ F idx.castSucc ω - expVal μ F)) *
              E.e (lam * lam * (δ idx * δ idx) / 8) =
              E.e (lam * lam * (δ idx * δ idx) / 8) *
              E.e (lam * (doobMart μ ℱ F idx.castSucc ω - expVal μ F)) :=
            Lean.Grind.CommSemiring.mul_comm _ _
          rw [← hcomm]; exact hmul
      have hih := ih (Nat.le_of_lt hk)
      have hpos2 := E.e_pos (lam * lam * (δ idx * δ idx) / 8)
      have hcomb := mul_le_mul_of_nonneg_left hih
        (by grind : 0 ≤ E.e (lam * lam * (δ idx * δ idx) / 8))
      have hadd_e : E.e (lam * lam * (δ idx * δ idx) / 8) *
          E.e (lam * lam * fsum (fun i : Fin k =>
            δ ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_of_lt hk)⟩ *
            δ ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_of_lt hk)⟩) / 8) =
          E.e (lam * lam * fsum (fun i : Fin (k + 1) =>
            δ ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩ *
            δ ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩) / 8) := by
        rw [← E.e_add]
        congr 1
        simp only [fsum]
        rw [Lean.Grind.Field.div_eq_mul_inv, Lean.Grind.Field.div_eq_mul_inv,
            Lean.Grind.Field.div_eq_mul_inv]
        grind
      have hcast_eq : (idx.castSucc : Fin (n + 1)) = ⟨k, Nat.lt_succ_of_le (Nat.le_of_lt hk)⟩ :=
        Fin.ext rfl
      rw [hcast_eq] at hstep_le
      grind
  have hfull := hind n (Nat.le_refl n)
  have hL : expVal μ (fun ω => E.e (lam * (F ω - expVal μ F))) =
      expVal μ (fun ω => E.e (lam * (doobMart μ ℱ F ⟨n, Nat.lt_succ_of_le (Nat.le_refl n)⟩ ω - expVal μ F))) := by
    apply expVal_congr_support; intro ω hw
    have hlast : (⟨n, Nat.lt_succ_of_le (Nat.le_refl n)⟩ : Fin (n + 1)) = Fin.last n := Fin.ext rfl
    rw [hlast, doobMart_last μ ℱ F hw]
  have hR : fsum (fun i : Fin n =>
      δ ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_refl n)⟩ *
      δ ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_refl n)⟩) = l2NormSq (matVec G.Γ c) := by
    unfold l2NormSq; apply fsum_congr; intro i; rfl
  rw [hL, ← hR]; exact hfull

/-- Theorem 27: Exact `Γ`-amplified Chernoff / Azuma–Hoeffding tail inequality:
    if `V = ‖Γ · c‖₂² > 0` and `t ≥ 0`, then
    `P_μ(F - E_μ F ≥ t) ≤ exp(-2 t² / ‖Γ · c‖₂²)`. -/
theorem azuma_hoeffding_gamma_tail {Ω n : Nat} (E : SubGaussianExp K)
    (μ : FinProb Ω K) (coord : Fin Ω → Fin n → Nat) (ℱ : ExposureFiltration Ω n)
    (G : GammaCouplingMatrix μ coord ℱ) (F : Fin Ω → K) (c : Fin n → K)
    (hF : IsHammingLipschitz coord F c) (t : K) (ht : 0 ≤ t)
    (hV : 0 < l2NormSq (matVec G.Γ c)) :
    expVal μ (fun ω => @ite K (t ≤ F ω - expVal μ F) (Classical.propDecidable _) 1 0) ≤
    E.e (-(2 * t * t / l2NormSq (matVec G.Γ c))) := by
  let V := l2NormSq (matVec G.Γ c)
  let lam := 4 * t / V
  have hlam : 0 ≤ lam := div_nonneg_of (mul_nonneg_of (by have := four_pos (K := K); grind) ht) (by grind)
  -- Markov's inequality on exp(lam * (F - E F)):
  have hmarkov : E.e (lam * t) *
      expVal μ (fun ω => @ite K (t ≤ F ω - expVal μ F) (Classical.propDecidable _) 1 0) ≤
      expVal μ (fun ω => E.e (lam * (F ω - expVal μ F))) := by
    rw [← expVal_const_mul]
    apply expVal_le_expVal; intro ω
    split
    · rename_i hge
      have hmul := mul_le_mul_of_nonneg_left hge hlam
      have hmono := E.e_mono hmul
      grind
    · have hpos := E.e_pos (lam * (F ω - expVal μ F)); grind
  have hmgf := azuma_hoeffding_gamma_mgf E μ coord ℱ G F c hF lam
  have hcomb : E.e (lam * t) *
      expVal μ (fun ω => @ite K (t ≤ F ω - expVal μ F) (Classical.propDecidable _) 1 0) ≤
      E.e (lam * lam * V / 8) := by grind
  have hneg_pos := E.e_pos (-(lam * t))
  have hmul := mul_le_mul_of_nonneg_left hcomb (by grind : 0 ≤ E.e (-(lam * t)))
  have hL : E.e (-(lam * t)) * (E.e (lam * t) *
      expVal μ (fun ω => @ite K (t ≤ F ω - expVal μ F) (Classical.propDecidable _) 1 0)) =
      expVal μ (fun ω => @ite K (t ≤ F ω - expVal μ F) (Classical.propDecidable _) 1 0) := by
    have h1 : E.e (-(lam * t)) * E.e (lam * t) = 1 := by
      rw [← E.e_add]; have h0 : -(lam * t) + lam * t = 0 := by grind
      rw [h0, E.e_zero]
    have hassoc : E.e (-(lam * t)) * (E.e (lam * t) *
        expVal μ (fun ω => @ite K (t ≤ F ω - expVal μ F) (Classical.propDecidable _) 1 0)) =
        (E.e (-(lam * t)) * E.e (lam * t)) *
        expVal μ (fun ω => @ite K (t ≤ F ω - expVal μ F) (Classical.propDecidable _) 1 0) := by
      exact (Lean.Grind.Semiring.mul_assoc _ _ _).symm
    rw [hassoc, h1]; grind
  have hR : E.e (-(lam * t)) * E.e (lam * lam * V / 8) =
      E.e (-(2 * t * t / V)) := by
    rw [← E.e_add]
    congr 1
    dsimp [lam]
    have hVne : V ≠ 0 := by grind
    have h8ne : (8 : K) ≠ 0 := by have h01 := Lean.Grind.OrderedRing.zero_lt_one (R := K); grind
    have hVinv : V * V⁻¹ = 1 := Lean.Grind.Field.mul_inv_cancel hVne
    have h8inv : (8 : K) * 8⁻¹ = 1 := Lean.Grind.Field.mul_inv_cancel h8ne
    rw [Lean.Grind.Field.div_eq_mul_inv, Lean.Grind.Field.div_eq_mul_inv,
        Lean.Grind.Field.div_eq_mul_inv]
    -- Show -(4*t*V⁻¹*t) + (4*t*V⁻¹)*(4*t*V⁻¹)*V*8⁻¹ = -(2*t*t*V⁻¹)
    have hsimp : (4 * t * V⁻¹) * (4 * t * V⁻¹) * V * 8⁻¹ = 2 * t * t * V⁻¹ := by
      have h1 : (4 * t * V⁻¹) * (4 * t * V⁻¹) * V = 16 * t * t * V⁻¹ * (V * V⁻¹) := by grind
      rw [h1, hVinv]
      have h2 : (16 : K) * t * t * V⁻¹ * 1 * 8⁻¹ = (2 * t * t * V⁻¹) * (8 * 8⁻¹) := by grind
      rw [h2, h8inv]; grind
    rw [hsimp]; grind
  rw [hL, hR] at hmul
  exact hmul

end MartonSamsonGammaMatrix

end DoobGammaInfluence

