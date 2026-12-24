/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module


public import MartingalePowerUnknownTickSizesSynthesis.Match
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# The likelihood ratio in closed form, and as a product over ticks
-/

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace MartingalePowerUnknownTickSizesSynthesis

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators Classical NNReal

/-- The inverse hyperbolic tangent. -/
def lam (θ : ℝ) : ℝ := (Real.log (1 + θ) - Real.log (1 - θ)) / 2

theorem lam_close {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1 / 2) : |lam θ - θ| ≤ 2 * θ ^ 3 := by
  have a1 := Real.abs_log_sub_add_sum_range_le (x := θ) (by rw [abs_of_nonneg h0]; linarith) 2
  have a2 := Real.abs_log_sub_add_sum_range_le (x := -θ) (by rw [abs_neg, abs_of_nonneg h0]; linarith) 2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, abs_neg, abs_of_nonneg h0, sub_neg_eq_add] at a1 a2
  have a3 : θ ^ 3 / (1 - θ) ≤ 2 * θ ^ 3 := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith [pow_nonneg h0 3]
  norm_num at a1 a2
  have b1 := abs_le.1 (a1.trans a3)
  have b2 := abs_le.1 (a2.trans a3)
  unfold lam
  rw [abs_le]
  constructor <;> nlinarith

theorem lam_bounds {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1 / 2) : 0 ≤ lam θ ∧ lam θ ≤ 2 * θ := by
  constructor
  · unfold lam
    have := Real.log_le_log (by linarith : 0 < 1 - θ) (by linarith : 1 - θ ≤ 1 + θ)
    linarith
  · have := (abs_le.1 (lam_close h0 h1)).2
    nlinarith [pow_le_pow_left₀ h0 h1 2]

theorem exp_lam {θ : ℝ} (h : |θ| < 1) (b : Bool) :
    1 + θ * sgn b = √(1 - θ ^ 2) * Real.exp (lam θ * sgn b) := by
  obtain ⟨h1, h2⟩ := abs_lt.1 h
  have p1 : 0 < 1 + θ := by linarith
  have p2 : 0 < 1 - θ := by linarith
  have e0 : √(1 - θ ^ 2) = Real.exp ((Real.log (1 + θ) + Real.log (1 - θ)) / 2) := by
    rw [show 1 - θ ^ 2 = Real.exp ((Real.log (1 + θ) + Real.log (1 - θ)) / 2) ^ 2 by
      rw [← Real.exp_nat_mul, show ((2 : ℕ) : ℝ) * ((Real.log (1 + θ) + Real.log (1 - θ)) / 2) =
        Real.log (1 + θ) + Real.log (1 - θ) by push_cast; ring, Real.exp_add, Real.exp_log p1,
        Real.exp_log p2]; ring]
    exact Real.sqrt_sq (Real.exp_pos _).le
  rw [e0, ← Real.exp_add]
  cases b
  · simp only [sgn, lam, Bool.false_eq_true, ite_false]
    rw [show (Real.log (1 + θ) + Real.log (1 - θ)) / 2 +
      (Real.log (1 + θ) - Real.log (1 - θ)) / 2 * -1 = Real.log (1 - θ) by ring, Real.exp_log p2]
    ring
  · simp only [sgn, lam, ite_true]
    rw [show (Real.log (1 + θ) + Real.log (1 - θ)) / 2 +
      (Real.log (1 + θ) - Real.log (1 - θ)) / 2 * 1 = Real.log (1 + θ) by ring, Real.exp_log p1]
    ring

/-- The word at position `t` of a sign sequence. -/
def wd (m : ℕ) (x : ℕ → Bool) (t : ℕ) : Fin m → Bool := fun j => x (t + j)

/-- The signed count of the word `w` among the first `k` ticks. -/
def mW (m : ℕ) (w : Fin m → Bool) (k : ℕ) (x : ℕ → Bool) : ℝ :=
  ∑ t ∈ Finset.range k, if wd m x t = w then mS m t x else 0

theorem mI_wd (m s t : ℕ) (x : ℕ → Bool) : mI m s t x = if wd m x s = wd m x t then 1 else 0 := by
  have : (∀ j < m, x (t + j) = x (s + j)) ↔ wd m x s = wd m x t := by
    rw [funext_iff, Fin.forall_iff]
    exact forall₂_congr fun j hj => eq_comm
  simp only [mI, this]

theorem mU_wd (m t : ℕ) (x : ℕ → Bool) : mU m t x = mW m (wd m x t) t x := by
  unfold mU mF mW
  exact Finset.sum_congr rfl fun s _ => by rw [mI_wd]; split_ifs <;> simp

variable {R : Finset ℝ} {m n : ℕ}

theorem mS_sig (ω : Rec R m n) (t : Fin n) : mS m t (sig ω) = sgn (ω.2 t).2 := by
  have : sig ω (m + t) = (ω.2 t).2 := by
    unfold sig
    rw [dite_eq_right (by omega)]
    simp
  rw [mS, this]

/-- For `|θ| < 1` the likelihood ratio is a product over words. -/
theorem LR_eq {θ : ℝ} (h : |θ| < 1) (ω : Rec R m n) :
    LR θ ω = √(1 - θ ^ 2) ^ n * ∏ w : Fin m → Bool, Real.cosh (lam θ * mW m w n (sig ω)) := by
  have h1 : ∀ H : (Fin m → Bool) → Bool, ∏ t : Fin n,
      (1 + θ * sgn (H (word ω t)) * sgn (ω.2 t).2) =
      √(1 - θ ^ 2) ^ n * ∏ w, Real.exp (lam θ * (sgn (H w) * mW m w n (sig ω))) := fun H => by
    have e1 : ∀ t : Fin n, 1 + θ * sgn (H (word ω t)) * sgn (ω.2 t).2 =
        √(1 - θ ^ 2) * Real.exp (lam θ * (sgn (H (word ω t)) * sgn (ω.2 t).2)) := fun t => by
      have : ∃ b, sgn b = sgn (H (word ω t)) * sgn (ω.2 t).2 := by
        cases H (word ω t) <;> cases (ω.2 t).2
        · exact ⟨true, by simp [sgn]⟩
        · exact ⟨false, by simp [sgn]⟩
        · exact ⟨false, by simp [sgn]⟩
        · exact ⟨true, by simp [sgn]⟩
      obtain ⟨b, hb⟩ := this
      rw [mul_assoc, ← hb, exp_lam h]
    rw [Finset.prod_congr rfl fun t _ => e1 t, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, ← Real.exp_sum, ← Real.exp_sum, ← Finset.mul_sum,
      ← Finset.mul_sum]
    congr 3
    have e2 : ∀ w, sgn (H w) * mW m w n (sig ω) =
        ∑ t : Fin n, if word ω t = w then sgn (H w) * sgn (ω.2 t).2 else 0 := fun w => by
      rw [mW, Finset.sum_range, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [mS_sig, mul_ite, mul_zero]
      rfl
    rw [Finset.sum_congr rfl fun w _ => e2 w, Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _)]
  unfold LR
  rw [Finset.sum_congr rfl fun H _ => h1 H, ← Finset.mul_sum]
  have h2 : ∑ H : (Fin m → Bool) → Bool, ∏ w, Real.exp (lam θ * (sgn (H w) * mW m w n (sig ω))) =
      ∏ w : Fin m → Bool, ∑ b : Bool, Real.exp (lam θ * (sgn b * mW m w n (sig ω))) := by
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  have h3 : ∀ w : Fin m → Bool, ∑ b : Bool, Real.exp (lam θ * (sgn b * mW m w n (sig ω))) =
      2 * Real.cosh (lam θ * mW m w n (sig ω)) := fun w => by
    rw [Fintype.sum_bool, Real.cosh_eq]
    simp only [sgn, ite_true, Bool.false_eq_true, ite_false]
    ring_nf
  rw [h2, Finset.prod_congr rfl fun w _ => h3 w, Finset.prod_mul_distrib, Finset.prod_const]
  have h4 : (Finset.univ : Finset (Fin m → Bool)).card = 2 ^ m := by simp
  rw [h4]
  have h5 : (1 / 2 : ℝ) ^ 2 ^ m * 2 ^ 2 ^ m = 1 := by rw [← mul_pow]; norm_num
  linear_combination (√(1 - θ ^ 2) ^ n * ∏ w : Fin m → Bool, Real.cosh (lam θ * mW m w n (sig ω))) * h5

theorem tanh_lam {θ : ℝ} (h : |θ| < 1) : √(1 - θ ^ 2) * Real.cosh (lam θ) = 1 ∧
    √(1 - θ ^ 2) * Real.sinh (lam θ) = θ := by
  have h1 := exp_lam h true
  have h2 := exp_lam h false
  simp only [sgn, ite_true, Bool.false_eq_true, ite_false] at h1 h2
  rw [mul_neg_one, mul_neg_one] at h2
  rw [mul_one, mul_one] at h1
  constructor
  · rw [Real.cosh_eq]; linarith
  · rw [Real.sinh_eq]; linarith

/-- For `|θ| < 1` the likelihood ratio is a product over ticks. -/
theorem LR_prod {θ : ℝ} (h : |θ| < 1) (ω : Rec R m n) :
    LR θ ω = ∏ t ∈ Finset.range n,
      (1 + θ * Real.tanh (lam θ * mU m t (sig ω)) * mS m t (sig ω)) := by
  rw [LR_eq h]
  set x := sig ω
  obtain ⟨k1, k2⟩ := tanh_lam h
  generalize n = N
  induction N with
  | zero => simp [mW]
  | succ N ih =>
    rw [Finset.prod_range_succ, ← ih]
    have e1 : ∀ w, mW m w (N + 1) x = mW m w N x + if wd m x N = w then mS m N x else 0 :=
      fun w => Finset.sum_range_succ _ _
    have e2 : ∀ w, Real.cosh (lam θ * mW m w (N + 1) x) = Real.cosh (lam θ * mW m w N x) *
        if w = wd m x N then Real.cosh (lam θ) * (1 + θ * Real.tanh (lam θ * mU m N x) * mS m N x)
          else 1 := fun w => by
      rw [e1]
      by_cases hw : w = wd m x N
      · rw [ite_eq_left hw, ite_eq_left hw.symm, mul_add, Real.cosh_add, hw, ← mU_wd,
          Real.tanh_eq_sinh_div_cosh]
        have hc := (Real.cosh_pos (lam θ * mU m N x)).ne'
        have hκ : √(1 - θ ^ 2) ≠ 0 := fun h0 => by rw [h0, zero_mul] at k1; norm_num at k1
        have q1 : Real.sinh (lam θ) = Real.cosh (lam θ) * θ := by
          apply mul_left_cancel₀ hκ
          rw [k2, ← mul_assoc, k1, one_mul]
        have q2 : Real.cosh (lam θ * mS m N x) = Real.cosh (lam θ) ∧
            Real.sinh (lam θ * mS m N x) = Real.sinh (lam θ) * mS m N x := by
          unfold mS sgn
          split_ifs
          · simp
          · simp
        rw [q2.1, q2.2, q1]
        field_simp
      · rw [ite_eq_right hw, ite_eq_right (Ne.symm hw), add_zero, mul_one]
    rw [Finset.prod_congr rfl fun w _ => e2 w, Finset.prod_mul_distrib,
      Finset.prod_ite_eq' Finset.univ (wd m x N), ite_eq_left (Finset.mem_univ _), pow_succ]
    linear_combination (√(1 - θ ^ 2) ^ N * ∏ w : Fin m → Bool, Real.cosh (lam θ * mW m w N x)) *
      (1 + θ * Real.tanh (lam θ * mU m N x) * mS m N x) * k1

theorem E0_LR {ν : {r // r ∈ R} → ℝ} (hν : IsLaw ν) (θ : ℝ) :
    E0 ν (fun ω : Rec R m n => LR θ ω) = 1 := by
  unfold LR
  rw [E0_mul_left, E0_sum]
  have h1 : ∀ H : (Fin m → Bool) → Bool, E0 ν (fun ω : Rec R m n => ∏ t : Fin n,
      (1 + θ * sgn (H (word ω t)) * sgn (ω.2 t).2)) = 1 := fun H => by
    have key : ∀ k ≤ n, E0 ν (fun ω : Rec R m n => ∏ t ∈ Finset.range k,
        (1 + θ * sgn (H (wd m (sig ω) t)) * mS m t (sig ω))) = 1 := fun k => by
      induction k with
      | zero => intro _; simp [E0_const hν]
      | succ k ih =>
        intro hk
        simp only [Finset.prod_range_succ, mul_add, mul_one]
        rw [E0_add, ih (by omega)]
        have e : ∀ x : ℕ → Bool, (∏ t ∈ Finset.range k, (1 + θ * sgn (H (wd m x t)) * mS m t x)) *
            (θ * sgn (H (wd m x k)) * mS m k x) =
            ((∏ t ∈ Finset.range k, (1 + θ * sgn (H (wd m x t)) * mS m t x)) *
              (θ * sgn (H (wd m x k)))) * mS m k x := fun x => by ring
        simp only [e]
        rw [E0_mS (F := fun x => (∏ t ∈ Finset.range k, (1 + θ * sgn (H (wd m x t)) * mS m t x)) *
          (θ * sgn (H (wd m x k)))) (by omega), add_zero]
        refine DepBelow.inv (p := m + k) (fun x y hxy => ?_) le_rfl
        have hw : ∀ t ≤ k, wd m x t = wd m y t := fun t ht => funext fun j => hxy _ (by omega)
        have hp : ∏ t ∈ Finset.range k, (1 + θ * sgn (H (wd m x t)) * mS m t x) =
            ∏ t ∈ Finset.range k, (1 + θ * sgn (H (wd m y t)) * mS m t y) :=
          Finset.prod_congr rfl fun t ht => by
            have ht' := Finset.mem_range.1 ht
            have q : mS m t x = mS m t y := mS_dep (p := m + k) (by omega) x y hxy
            rw [hw t (by omega), q]
        simp only [hp, hw k le_rfl]
    refine Eq.trans (E0_congr fun ω => ?_) (key n le_rfl)
    rw [Finset.prod_range]
    exact Finset.prod_congr rfl fun t _ => by rw [mS_sig]; rfl
  rw [Finset.sum_congr rfl fun H _ => h1 H, Finset.sum_const, Finset.card_univ]
  have h4 : Fintype.card ((Fin m → Bool) → Bool) = 2 ^ 2 ^ m := by simp
  rw [h4, nsmul_one, Nat.cast_pow, Nat.cast_ofNat, ← mul_pow]
  norm_num

end MartingalePowerUnknownTickSizesSynthesis
