/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module


public import MartingalePowerUnknownTickSizesSynthesis.Binary
public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Two weights have different best directions

Let `ρ > 0`. The normalized move of the weight `∏ cosh(a zᵢ)`, `a > 0`, from `z` to `z + ρ y x` is
compared over `x` in the closed unit ball, for a fixed `y ≥ 0`. If two coordinates of `z` are nonzero
and have different absolute values, then no `x` is best for two different positive amplitudes.
-/

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace MartingalePowerUnknownTickSizesSynthesis

open Filter Topology

/-- The function `(exp t - 1) / t`, extended by `1` at `0`. -/
def eq1 (t : ℝ) : ℝ := dslope Real.exp 0 t

theorem mul_eq1 (t : ℝ) : t * eq1 t = Real.exp t - 1 := by
  have := sub_smul_dslope Real.exp 0 t
  simpa [eq1] using this

theorem eq1_zero : eq1 0 = 1 := by
  rw [eq1, dslope_same, Real.deriv_exp, Real.exp_zero]

theorem continuous_eq1 : Continuous eq1 := by
  rw [continuous_iff_continuousAt]
  intro t
  by_cases ht : t = 0
  · subst ht; exact continuousAt_dslope_same.2 Real.differentiableAt_exp
  · exact (continuousAt_dslope_of_ne ht).2 Real.continuous_exp.continuousAt

/-- The convexity of `τ ↦ (exp (y τ) - 1) / y`. -/
theorem eq1_tangent {y : ℝ} (hy : 0 ≤ y) (τ τ' : ℝ) :
    Real.exp (y * τ) * (τ' - τ) ≤ τ' * eq1 (y * τ') - τ * eq1 (y * τ) := by
  rcases hy.eq_or_lt with rfl | hy
  · simp [eq1_zero]
  · refine le_of_mul_le_mul_left ?_ hy
    have h1 := mul_eq1 (y * τ)
    have h2 := mul_eq1 (y * τ')
    have h3 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (y * τ' - y * τ))
      (Real.exp_pos (y * τ)).le
    rw [← Real.exp_add, add_sub_cancel] at h3
    linarith

theorem sinh_ratio {a b x y : ℝ} (ha : 0 < a) (hab : a < b) (hx : 0 < x) (hxy : x < y) :
    Real.sinh (b * x) * Real.sinh (a * y) < Real.sinh (b * y) * Real.sinh (a * x) := by
  -- the numerator of the derivative of the ratio is positive
  have h1 : ∀ t, 0 < t → 0 < b * Real.cosh (b * t) * Real.sinh (a * t) -
      a * Real.sinh (b * t) * Real.cosh (a * t) := by
    let f : ℝ → ℝ := fun t => b * Real.cosh (b * t) * Real.sinh (a * t) -
      a * Real.sinh (b * t) * Real.cosh (a * t)
    have hd : ∀ t, HasDerivAt f ((b ^ 2 - a ^ 2) * (Real.sinh (b * t) * Real.sinh (a * t))) t := by
      intro t
      have d1 := ((hasDerivAt_id t).const_mul b).cosh
      have d2 := ((hasDerivAt_id t).const_mul a).sinh
      have d3 := ((hasDerivAt_id t).const_mul b).sinh
      have d4 := ((hasDerivAt_id t).const_mul a).cosh
      have := ((d1.const_mul b).mul d2).sub ((d3.const_mul a).mul d4)
      refine this.congr_deriv ?_
      simp only [id, mul_one]; ring
    have hmono : StrictMonoOn f (Set.Ici 0) := by
      refine strictMonoOn_of_deriv_pos (convex_Ici 0)
        (fun t _ => (hd t).continuousAt.continuousWithinAt) fun t ht => ?_
      rw [interior_Ici] at ht
      rw [(hd t).deriv]
      have ht : 0 < t := ht
      have hb : 0 < b := ha.trans hab
      have e1 : 0 < Real.sinh (b * t) := Real.sinh_pos_iff.2 (by positivity)
      have e2 : 0 < Real.sinh (a * t) := Real.sinh_pos_iff.2 (by positivity)
      have e3 : 0 < b ^ 2 - a ^ 2 := by nlinarith
      positivity
    intro t ht
    have := hmono (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 ht.le) ht
    simpa [f] using this
  have hs : ∀ t, 0 < t → 0 < Real.sinh (a * t) := fun t ht => Real.sinh_pos_iff.2 (by positivity)
  let q : ℝ → ℝ := fun t => Real.sinh (b * t) / Real.sinh (a * t)
  have hd : ∀ t, 0 < t → HasDerivAt q ((b * Real.cosh (b * t) * Real.sinh (a * t) -
      a * Real.sinh (b * t) * Real.cosh (a * t)) / Real.sinh (a * t) ^ 2) t := by
    intro t ht
    have d2 := ((hasDerivAt_id t).const_mul a).sinh
    have d3 := ((hasDerivAt_id t).const_mul b).sinh
    refine (d3.div d2 (hs t ht).ne').congr_deriv ?_
    simp only [id, mul_one]; ring
  have hmono : StrictMonoOn q (Set.Ioi 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioi 0)
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt) fun t ht => ?_
    rw [interior_Ioi] at ht
    rw [(hd t ht).deriv]
    exact div_pos (h1 t ht) (pow_pos (hs t ht) 2)
  have h2 := hmono (Set.mem_Ioi.2 hx) (Set.mem_Ioi.2 (hx.trans hxy)) hxy
  exact (div_lt_div_iff₀ (hs x hx) (hs y (hx.trans hxy))).1 h2

/-- For `0 < a < b` the ratio `tanh (b x) / tanh (a x)` takes different values at different points
`0 < x < y`. Here the denominators are cleared. -/
theorem tanh_ratio_ne {a b x y : ℝ} (ha : 0 < a) (hab : a < b) (hx : 0 < x) (hxy : x < y) :
    Real.sinh (a * x) * Real.cosh (a * y) * (Real.sinh (b * y) * Real.cosh (b * x)) ≠
      Real.sinh (a * y) * Real.cosh (a * x) * (Real.sinh (b * x) * Real.cosh (b * y)) := by
  -- sums and differences turn the claim into the comparison of `sinh` ratios
  have h1 := sinh_ratio ha hab (show 0 < y - x by linarith) (show y - x < y + x by linarith)
  have e1 : ∀ c : ℝ, Real.sinh (c * (y + x)) = Real.sinh (c * y) * Real.cosh (c * x) +
      Real.cosh (c * y) * Real.sinh (c * x) := fun c => by rw [mul_add, Real.sinh_add]
  have e2 : ∀ c : ℝ, Real.sinh (c * (y - x)) = Real.sinh (c * y) * Real.cosh (c * x) -
      Real.cosh (c * y) * Real.sinh (c * x) := fun c => by rw [mul_sub, Real.sinh_sub]
  rw [e1, e1, e2, e2] at h1
  intro h2
  nlinarith

variable {D : ℕ}

/-- The normalized move `(ch a (z + ρ y x) - ch a z) / y`, extended to `y = 0`. -/
def gA (ρ a : ℝ) (z : Fin D → ℝ) (y : ℝ) (x : Fin D → ℝ) : ℝ :=
  (1 / 2) ^ D * ∑ ε : Fin D → Bool, Real.exp (∑ i, a * sg ε i * z i) *
    ((∑ i, a * ρ * sg ε i * x i) * eq1 (y * ∑ i, a * ρ * sg ε i * x i))

theorem continuous_gA (ρ a : ℝ) :
    Continuous fun p : (Fin D → ℝ) × ℝ × (Fin D → ℝ) => gA ρ a p.1 p.2.1 p.2.2 := by
  unfold gA
  refine continuous_const.mul (continuous_finsetSum _ fun ε _ => ?_)
  refine Continuous.mul (by fun_prop) (Continuous.mul (by fun_prop) ?_)
  exact continuous_eq1.comp (by fun_prop)

theorem mul_gA (ρ a : ℝ) (z : Fin D → ℝ) (y : ℝ) (x : Fin D → ℝ) :
    y * gA ρ a z y x = ch a (fun i => z i + ρ * y * x i) - ch a z := by
  rw [ch_eq, ch_eq, ← mul_sub, ← Finset.sum_sub_distrib, gA, mul_left_comm, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun ε _ => ?_
  have e1 : ∑ i, a * sg ε i * (z i + ρ * y * x i) =
      ∑ i, a * sg ε i * z i + y * ∑ i, a * ρ * sg ε i * x i := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  have h1 := mul_eq1 (y * ∑ i, a * ρ * sg ε i * x i)
  rw [e1, Real.exp_add]
  calc _ = Real.exp (∑ i, a * sg ε i * z i) *
        (y * (∑ i, a * ρ * sg ε i * x i) * eq1 (y * ∑ i, a * ρ * sg ε i * x i)) := by ring
    _ = _ := by rw [h1]; ring

theorem gA_zero (ρ a : ℝ) (z : Fin D → ℝ) (y : ℝ) : gA ρ a z y 0 = 0 := by simp [gA]

theorem sl_eq_sum (a : ℝ) (i : Fin D) (w : Fin D → ℝ) : sl a i w =
    (1 / 2) ^ D * ∑ ε : Fin D → Bool, a * sg ε i * Real.exp (∑ j, a * sg ε j * w j) := by
  have h1 : ∀ j, (if j = i then Real.sinh (a * w j) else Real.cosh (a * w j)) =
      (1 / 2) * ∑ e : Bool, (if j = i then sgn e else 1) * Real.exp (a * sgn e * w j) := by
    intro j
    rw [Fintype.sum_bool]
    simp only [sgn, ite_true, Bool.false_eq_true, ite_false]
    split_ifs
    · rw [Real.sinh_eq, show a * 1 * w j = a * w j by ring,
        show a * -1 * w j = -(a * w j) by ring]; ring
    · rw [Real.cosh_eq, show a * 1 * w j = a * w j by ring,
        show a * -1 * w j = -(a * w j) by ring]; ring
  have h2 : Real.sinh (a * w i) * ∏ j ∈ Finset.univ.erase i, Real.cosh (a * w j) =
      ∏ j, (if j = i then Real.sinh (a * w j) else Real.cosh (a * w j)) := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), ite_eq_left rfl]
    congr 1
    exact Finset.prod_congr rfl fun j hj => (ite_eq_right (Finset.ne_of_mem_erase hj)).symm
  rw [sl, mul_assoc, h2]
  simp_rw [h1]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Finset.prod_univ_sum, Fintype.piFinset_univ, mul_left_comm, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun ε _ => ?_
  rw [Finset.prod_mul_distrib, ← Real.exp_sum, Finset.prod_ite_eq' Finset.univ i]
  simp only [Finset.mem_univ, ite_true]; rw [mul_assoc]; rfl

/-- The tangent inequality for the normalized move. -/
theorem gA_tangent (ρ a : ℝ) (z : Fin D → ℝ) {y : ℝ} (hy : 0 ≤ y) (x x' : Fin D → ℝ) :
    ∑ i, ρ * sl a i (fun j => z j + ρ * y * x j) * (x' i - x i) ≤ gA ρ a z y x' - gA ρ a z y x := by
  have h1 : ∀ ε : Fin D → Bool, Real.exp (∑ i, a * sg ε i * (z i + ρ * y * x i)) *
      (∑ i, a * ρ * sg ε i * (x' i - x i)) ≤ Real.exp (∑ i, a * sg ε i * z i) *
      ((∑ i, a * ρ * sg ε i * x' i) * eq1 (y * ∑ i, a * ρ * sg ε i * x' i)) -
      Real.exp (∑ i, a * sg ε i * z i) *
      ((∑ i, a * ρ * sg ε i * x i) * eq1 (y * ∑ i, a * ρ * sg ε i * x i)) := by
    intro ε
    have e1 : ∑ i, a * sg ε i * (z i + ρ * y * x i) =
        ∑ i, a * sg ε i * z i + y * ∑ i, a * ρ * sg ε i * x i := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    have e2 : ∑ i, a * ρ * sg ε i * (x' i - x i) =
        ∑ i, a * ρ * sg ε i * x' i - ∑ i, a * ρ * sg ε i * x i := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [e1, e2, Real.exp_add, mul_assoc, ← mul_sub]
    exact mul_le_mul_of_nonneg_left (eq1_tangent hy _ _) (Real.exp_pos _).le
  have h2 := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ε (_ : ε ∈ Finset.univ) => h1 ε)
    (show (0 : ℝ) ≤ (1 / 2) ^ D by positivity)
  rw [Finset.sum_sub_distrib, mul_sub] at h2
  refine le_trans (le_of_eq ?_) h2
  simp_rw [sl_eq_sum, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ε _ => Finset.sum_congr rfl fun i _ => by ring

/-- The closed unit ball. -/
def ball1 (D : ℕ) : Set (Fin D → ℝ) := {x | ∑ i, x i ^ 2 ≤ 1}

theorem isCompact_ball1 : IsCompact (ball1 D) := by
  refine Metric.isCompact_of_isClosed_isBounded (isClosed_le (by fun_prop) continuous_const) ?_
  refine (Metric.isBounded_closedBall (x := (0 : Fin D → ℝ)) (r := 1)).subset fun x hx => ?_
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  rw [Real.norm_eq_abs, abs_le_one_iff_mul_self_le_one, ← sq]
  exact (Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)).trans hx

/-- Let `ρ > 0`, `a > 0`, `y ≥ 0` and let `z` have a nonzero coordinate. A best `x` in the closed unit
ball has norm one and is a positive multiple of the gradient at the point it leads to. -/
theorem best_direction {ρ a : ℝ} (hρ : 0 < ρ) (ha : 0 < a) {z : Fin D → ℝ} {i₀ : Fin D}
    (hz : z i₀ ≠ 0) {y : ℝ} (hy : 0 ≤ y) {x : Fin D → ℝ} (hx : x ∈ ball1 D)
    (hmax : ∀ x' ∈ ball1 D, gA ρ a z y x' ≤ gA ρ a z y x) :
    ∃ k > 0, (∀ i, x i = k * sl a i fun j => z j + ρ * y * x j) ∧ ∑ i, x i ^ 2 = 1 ∧
      0 < gA ρ a z y x := by
  set w : Fin D → ℝ := fun j => z j + ρ * y * x j with hw
  -- a nonzero gradient gives a direction of growth
  have dir : ∀ v : Fin D → ℝ, (∃ i, v i ≠ 0) → 0 < ∑ i, v i ^ 2 := fun v ⟨i, hi⟩ =>
    lt_of_lt_of_le (by positivity) (Finset.single_le_sum (fun j _ => sq_nonneg (v j))
      (Finset.mem_univ i))
  have slne : ∀ v : Fin D → ℝ, ∀ i, v i ≠ 0 → sl a i v ≠ 0 := by
    intro v i hi
    have h1 : Real.sinh (a * v i) ≠ 0 := by
      rw [ne_eq, Real.sinh_eq_zero]; exact mul_ne_zero ha.ne' hi
    exact mul_ne_zero (mul_ne_zero ha.ne' h1)
      (Finset.prod_ne_zero_iff.2 fun j _ => (Real.cosh_pos _).ne')
  have unit : ∀ v : Fin D → ℝ, 0 < ∑ i, v i ^ 2 →
      ∑ i, (v i / √(∑ i, v i ^ 2)) ^ 2 = 1 := by
    intro v hv
    simp_rw [div_pow, Real.sq_sqrt hv.le]
    rw [← Finset.sum_div, div_self hv.ne']
  have dot : ∀ v : Fin D → ℝ, 0 < ∑ i, v i ^ 2 →
      ∑ i, v i * (v i / √(∑ i, v i ^ 2)) = √(∑ i, v i ^ 2) := by
    intro v hv
    have : ∀ i, v i * (v i / √(∑ i, v i ^ 2)) = v i ^ 2 / √(∑ i, v i ^ 2) := fun i => by ring
    simp_rw [this]
    rw [← Finset.sum_div, div_eq_iff (Real.sqrt_pos.2 hv).ne', Real.mul_self_sqrt hv.le]
  have hpos : 0 < gA ρ a z y x := by
    set v : Fin D → ℝ := fun i => sl a i z with hv
    have hv0 := dir v ⟨i₀, slne z i₀ hz⟩
    have h1 := gA_tangent ρ a z hy 0 fun i => v i / √(∑ i, v i ^ 2)
    rw [gA_zero, sub_zero] at h1
    simp only [Pi.zero_apply, mul_zero, add_zero, sub_zero] at h1
    have h2 : ∑ i, ρ * sl a i z * (v i / √(∑ i, v i ^ 2)) = ρ * √(∑ i, v i ^ 2) := by
      have h6 := congrArg (ρ * ·) (dot v hv0)
      simp only [Finset.mul_sum] at h6
      rw [← h6]
      exact Finset.sum_congr rfl fun i _ => by rw [mul_assoc]
    have h3 := hmax (fun i => v i / √(∑ i, v i ^ 2)) (unit v hv0).le
    have h4 : 0 < ρ * √(∑ i, v i ^ 2) := mul_pos hρ (Real.sqrt_pos.2 hv0)
    have h5 : ρ * √(∑ i, v i ^ 2) ≤ gA ρ a z y fun i => v i / √(∑ i, v i ^ 2) := h2 ▸ h1
    linarith
  have hw0 : ∃ i, w i ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have h1 := mul_gA ρ a z y x
    have h2 : ch a w = 1 := by simp [ch, hcon]
    have h3 : 1 < ch a z := by
      have h4 := ch_tangent a 1 (-z i₀) i₀ z
      have h5 : (1 : ℝ) < Real.cosh (a * z i₀) := Real.one_lt_cosh.2 (mul_ne_zero ha.ne' hz)
      rw [ch, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀)]
      exact lt_of_lt_of_le h5 (le_mul_of_one_le_right (Real.cosh_pos _).le
        (Finset.one_le_prod₀ fun _ _ => Real.one_le_cosh _))
    have h4 : 0 ≤ y * gA ρ a z y x := mul_nonneg hy hpos.le
    rw [h1] at h4
    change 0 ≤ ch a w - ch a z at h4
    linarith
  set v : Fin D → ℝ := fun i => sl a i w with hv
  obtain ⟨j₀, hj₀⟩ := hw0
  have hv0 := dir v ⟨j₀, slne w j₀ hj₀⟩
  set n := √(∑ i, v i ^ 2) with hn
  have hn0 : 0 < n := Real.sqrt_pos.2 hv0
  have h1 := (gA_tangent ρ a z hy x fun i => v i / n).trans
    (sub_nonpos.2 (hmax _ (unit v hv0).le))
  have h2 : ∑ i, ρ * sl a i w * (v i / n - x i) = ρ * (n - ∑ i, v i * x i) := by
    have h6 : ∑ i, v i * (v i / n) = n := dot v hv0
    calc _ = ∑ i, ρ * (v i * (v i / n) - v i * x i) :=
          Finset.sum_congr rfl fun i _ => by simp only [hv]; ring
      _ = _ := by rw [← Finset.mul_sum, Finset.sum_sub_distrib, h6]
  have h3 : n ≤ ∑ i, v i * x i := by
    have h4 : ρ * (n - ∑ i, v i * x i) ≤ 0 := h2 ▸ h1
    nlinarith
  have h5 : ∑ i, (x i - v i / n) ^ 2 ≤ 0 := by
    have e : ∀ i, (x i - v i / n) ^ 2 = x i ^ 2 - 2 / n * (v i * x i) + (v i / n) ^ 2 := by
      intro i; field_simp; ring
    simp_rw [e]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, unit v hv0]
    have h6 : 2 / n * n ≤ 2 / n * ∑ i, v i * x i := mul_le_mul_of_nonneg_left h3 (by positivity)
    have h7 : 2 / n * n = 2 := by field_simp
    have h8 : ∑ i, x i ^ 2 ≤ 1 := hx
    linarith
  have h6 : ∀ i, x i = v i / n := by
    intro i
    have h7 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg (x i - v i / n)).1
      (le_antisymm h5 (Finset.sum_nonneg fun i _ => sq_nonneg _)) i (Finset.mem_univ i)
    have := pow_eq_zero_iff two_ne_zero |>.1 h7
    linarith
  refine ⟨1 / n, by positivity, fun i => ?_, ?_, hpos⟩
  · rw [h6 i, hv]; ring
  · simp_rw [h6]; exact unit v hv0

theorem dir_mul_cosh {a k : ℝ} {x w : Fin D → ℝ} (i : Fin D) (h : x i = k * sl a i w) :
    x i * Real.cosh (a * w i) = k * a * ch a w * Real.sinh (a * w i) := by
  rw [h, sl, ch, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]; ring

/-- Two different positive amplitudes have no common best direction at a point with two nonzero
coordinates of different absolute values. -/
theorem no_common_best {ρ a b : ℝ} (hρ : 0 < ρ) (ha : 0 < a) (hab : a < b) {z : Fin D → ℝ}
    {i₀ i₁ : Fin D} (h0 : z i₀ ≠ 0) (h1 : z i₁ ≠ 0) (h01 : |z i₀| ≠ |z i₁|) {y : ℝ} (hy : 0 ≤ y)
    {x : Fin D → ℝ} (hx : x ∈ ball1 D)
    (hmax : ∀ x' ∈ ball1 D, gA ρ a z y x' ≤ gA ρ a z y x) :
    ¬ ∀ x' ∈ ball1 D, gA ρ b z y x' ≤ gA ρ b z y x := by
  intro hmax'
  have hb := ha.trans hab
  obtain ⟨k, hk, e1, -, -⟩ := best_direction hρ ha h0 hy hx hmax
  obtain ⟨k', hk', e2, -, -⟩ := best_direction hρ hb h0 hy hx hmax'
  set w : Fin D → ℝ := fun j => z j + ρ * y * x j with hw
  have wne : ∀ i, z i ≠ 0 → w i ≠ 0 := by
    intro i hi hwi
    have h2 : x i = 0 := by rw [e1 i, sl, hwi]; simp
    apply hi
    have h3 : w i = z i + ρ * y * x i := rfl
    rw [hwi, h2] at h3; linarith
  have w0 := wne _ h0
  have w1 := wne _ h1
  have xne : ∀ i, w i ≠ 0 → x i ≠ 0 := by
    intro i hi
    rw [e1 i, sl]
    have h1 : Real.sinh (a * w i) ≠ 0 := by
      rw [ne_eq, Real.sinh_eq_zero]; exact mul_ne_zero ha.ne' hi
    exact mul_ne_zero hk.ne' (mul_ne_zero (mul_ne_zero ha.ne' h1)
      (Finset.prod_ne_zero_iff.2 fun j _ => (Real.cosh_pos _).ne'))
  have x0 := xne _ w0
  have x1 := xne _ w1
  have cr : ∀ c l : ℝ, (∀ i, x i = l * sl c i w) →
      x i₀ * Real.cosh (c * w i₀) * Real.sinh (c * w i₁) =
        x i₁ * Real.cosh (c * w i₁) * Real.sinh (c * w i₀) := by
    intro c l hl
    rw [dir_mul_cosh i₀ (hl i₀), dir_mul_cosh i₁ (hl i₁)]; ring
  have c1 := cr a k e1
  have c2 := cr b k' e2
  have habs : |w i₀| = |w i₁| := by
    by_contra hne
    have q : Real.cosh (a * w i₀) * Real.sinh (a * w i₁) *
        (Real.cosh (b * w i₁) * Real.sinh (b * w i₀)) =
        Real.cosh (a * w i₁) * Real.sinh (a * w i₀) *
        (Real.cosh (b * w i₀) * Real.sinh (b * w i₁)) := by
      have hx01 : x i₀ * x i₁ ≠ 0 := mul_ne_zero x0 x1
      refine mul_left_cancel₀ hx01 ?_
      calc _ = (x i₀ * Real.cosh (a * w i₀) * Real.sinh (a * w i₁)) *
            (x i₁ * Real.cosh (b * w i₁) * Real.sinh (b * w i₀)) := by ring
        _ = (x i₁ * Real.cosh (a * w i₁) * Real.sinh (a * w i₀)) *
            (x i₀ * Real.cosh (b * w i₀) * Real.sinh (b * w i₁)) := by rw [c1, c2]
        _ = _ := by ring
    have q' : Real.cosh (a * |w i₀|) * Real.sinh (a * |w i₁|) *
        (Real.cosh (b * |w i₁|) * Real.sinh (b * |w i₀|)) =
        Real.cosh (a * |w i₁|) * Real.sinh (a * |w i₀|) *
        (Real.cosh (b * |w i₀|) * Real.sinh (b * |w i₁|)) := by
      rcases abs_choice (w i₀) with h2 | h2 <;> rcases abs_choice (w i₁) with h3 | h3 <;>
        rw [h2, h3] <;> (try simp only [mul_neg, Real.cosh_neg, Real.sinh_neg]) <;> linarith
    rcases lt_or_gt_of_ne hne with h2 | h2
    · refine tanh_ratio_ne ha hab (abs_pos.2 w0) h2 ?_
      linarith
    · refine tanh_ratio_ne ha hab (abs_pos.2 w1) h2 ?_
      linarith
  have hz0 : z i₀ = w i₀ - ρ * y * x i₀ := by rw [hw]; ring
  have hz1 : z i₁ = w i₁ - ρ * y * x i₁ := by rw [hw]; ring
  have hs1 : Real.sinh (a * w i₁) ≠ 0 := by
    rw [ne_eq, Real.sinh_eq_zero]; exact mul_ne_zero ha.ne' w1
  have hc1 := (Real.cosh_pos (a * w i₁)).ne'
  rcases abs_eq_abs.1 habs with h2 | h2
  · have h3 : x i₀ = x i₁ := by
      rw [h2] at c1
      exact mul_right_cancel₀ hc1 (mul_right_cancel₀ hs1 c1)
    exact h01 (by rw [hz0, hz1, h2, h3])
  · have h3 : x i₀ = -x i₁ := by
      rw [h2, mul_neg, Real.cosh_neg, Real.sinh_neg] at c1
      refine mul_right_cancel₀ hc1 (mul_right_cancel₀ hs1 ?_)
      linarith
    exact h01 (by rw [hz0, hz1, h2, h3, ← abs_neg]; congr 1; ring)

attribute [local irreducible] gA in
/-- Near such a point and radius, one direction cannot be nearly best for both amplitudes. -/
theorem exists_direction_gap {ρ a b : ℝ} (hρ : 0 < ρ) (ha : 0 < a) (hab : a < b) {z : Fin D → ℝ}
    {i₀ i₁ : Fin D} (h0 : z i₀ ≠ 0) (h1 : z i₁ ≠ 0) (h01 : |z i₀| ≠ |z i₁|) {y : ℝ} (hy : 0 ≤ y) :
    ∃ ea eb : Fin D → ℝ, ∑ i, ea i ^ 2 = 1 ∧ ∑ i, eb i ^ 2 = 1 ∧ 0 < gA ρ a z y ea ∧
      0 < gA ρ b z y eb ∧ ∃ κ > 0, κ < gA ρ a z y ea + gA ρ b z y eb ∧
        ∃ ϖ > 0, ∀ z' y', dist z' z ≤ ϖ → |y' - y| ≤ ϖ →
        ∀ x ∈ ball1 D, gA ρ a z' y' x + gA ρ b z' y' x ≤
          gA ρ a z y ea + gA ρ b z y eb - κ := by
  have hne : (ball1 D).Nonempty := ⟨0, by simp [ball1]⟩
  have hc : ∀ c, Continuous fun x => gA ρ c z y x := fun c =>
    (continuous_gA ρ c).comp (by fun_prop : Continuous fun x : Fin D → ℝ => (z, y, x))
  obtain ⟨ea, hea, ma⟩ := isCompact_ball1.exists_isMaxOn hne (hc a).continuousOn
  obtain ⟨eb, heb, mb⟩ := isCompact_ball1.exists_isMaxOn hne (hc b).continuousOn
  obtain ⟨x₀, hx₀, m₀⟩ := isCompact_ball1.exists_isMaxOn hne ((hc a).add (hc b)).continuousOn
  have ma' : ∀ x' ∈ ball1 D, gA ρ a z y x' ≤ gA ρ a z y ea := fun x' hx' => ma hx'
  have mb' : ∀ x' ∈ ball1 D, gA ρ b z y x' ≤ gA ρ b z y eb := fun x' hx' => mb hx'
  obtain ⟨-, -, -, ua, pa⟩ := best_direction hρ ha h0 hy hea ma'
  obtain ⟨-, -, -, ub, pb⟩ := best_direction hρ (ha.trans hab) h0 hy heb mb'
  set S := gA ρ a z y ea + gA ρ b z y eb with hS
  have hlt : gA ρ a z y x₀ + gA ρ b z y x₀ < S := by
    by_contra hcon
    have h2 := ma' x₀ hx₀
    have h3 := mb' x₀ hx₀
    exact no_common_best hρ ha hab h0 h1 h01 hy hx₀
      (fun x' hx' => (ma' x' hx').trans (by linarith))
      (fun x' hx' => (mb' x' hx').trans (by linarith))
  have hx0 : 0 ≤ gA ρ a z y x₀ + gA ρ b z y x₀ := by
    have := m₀ (show (0 : Fin D → ℝ) ∈ ball1 D by simp [ball1])
    simpa [gA_zero] using this
  set κ := (S - (gA ρ a z y x₀ + gA ρ b z y x₀)) / 2 with hκ
  have hκ0 : 0 < κ := by linarith
  refine ⟨ea, eb, ua, ub, pa, pb, κ, hκ0, by linarith, ?_⟩
  -- uniform continuity on a compact neighborhood
  have hG : Continuous fun p : ((Fin D → ℝ) × ℝ) × (Fin D → ℝ) =>
      gA ρ a p.1.1 p.1.2 p.2 + gA ρ b p.1.1 p.1.2 p.2 :=
    ((continuous_gA ρ a).comp (by fun_prop : Continuous fun p : ((Fin D → ℝ) × ℝ) × (Fin D → ℝ) =>
      (p.1.1, p.1.2, p.2))).add ((continuous_gA ρ b).comp (by fun_prop : Continuous
        fun p : ((Fin D → ℝ) × ℝ) × (Fin D → ℝ) => (p.1.1, p.1.2, p.2)))
  have hO : IsOpen {p : ((Fin D → ℝ) × ℝ) × (Fin D → ℝ) |
      gA ρ a p.1.1 p.1.2 p.2 + gA ρ b p.1.1 p.1.2 p.2 < S - κ} := isOpen_lt hG continuous_const
  have hsub : ({(z, y)} : Set ((Fin D → ℝ) × ℝ)) ×ˢ ball1 D ⊆
      {p : ((Fin D → ℝ) × ℝ) × (Fin D → ℝ) |
        gA ρ a p.1.1 p.1.2 p.2 + gA ρ b p.1.1 p.1.2 p.2 < S - κ} := by
    rintro ⟨p, x⟩ ⟨hp, hx⟩
    rw [Set.mem_singleton_iff] at hp
    subst hp
    have h2 : gA ρ a z y x + gA ρ b z y x ≤ gA ρ a z y x₀ + gA ρ b z y x₀ := m₀ hx
    simp only [Set.mem_ofPred_eq]
    linarith
  obtain ⟨U, V, hU, -, hzU, hV, hUV⟩ := generalized_tube_lemma isCompact_singleton
    isCompact_ball1 hO hsub
  obtain ⟨ϖ, hϖ, hball⟩ := Metric.isOpen_iff.1 hU (z, y) (hzU rfl)
  refine ⟨ϖ / 2, by linarith, fun z' y' hz' hy' x hx => ?_⟩
  have h2 : (z', y') ∈ U := hball (by
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨by simp only; linarith, by simp only [Real.dist_eq]; linarith⟩)
  have h3 := hUV (Set.mk_mem_prod h2 (hV hx))
  exact le_of_lt h3

end MartingalePowerUnknownTickSizesSynthesis
