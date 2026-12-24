/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module


public import MartingalePowerUnknownTickSizesSynthesis.Grid

/-!
# The two tick scores

The price increment and the sign of one tick have correlation `ρ = ratio ν`. This file splits the
sign into the normalized price and an uncorrelated remainder.
-/

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace MartingalePowerUnknownTickSizesSynthesis

open Filter Topology
open scoped BigOperators Classical NNReal

variable {R : Finset ℝ}

/-- The second moment of the magnitude. -/
def sec (ν : {r // r ∈ R} → ℝ) : ℝ := ∑ r, ν r * (r : ℝ) ^ 2

/-- The mean of the magnitude. -/
def mea (ν : {r // r ∈ R} → ℝ) : ℝ := ∑ r, ν r * (r : ℝ)

theorem ratio_def (ν : {r // r ∈ R} → ℝ) : ratio ν = mea ν / √(sec ν) := rfl

theorem sec_pos (hR : ∀ r ∈ R, 0 < r) (hcard : 2 ≤ R.card) {ν : {r // r ∈ R} → ℝ}
    (hν : FullLaw ν) : 0 < sec ν := by
  obtain ⟨r, hr⟩ := Finset.card_pos.1 (show 0 < R.card by omega)
  exact Finset.sum_pos (fun s _ => mul_pos (hν.1 s) (pow_pos (hR _ s.2) 2)) ⟨⟨r, hr⟩, Finset.mem_univ _⟩

/-- The normalized mean `ρ = μ / √v` lies strictly between `0` and `1`. -/
theorem ratio_mem_Ioo (R : Finset ℝ) (hR : ∀ r ∈ R, 0 < r) (hcard : 2 ≤ R.card)
    (ν : {r // r ∈ R} → ℝ) (hν : FullLaw ν) :
    0 < ratio ν ∧ ratio ν < 1 := by
  have hv := sec_pos hR hcard hν
  obtain ⟨r, hr, r', hr', hne⟩ := Finset.one_lt_card.1 (show 1 < R.card by omega)
  have hμ : 0 < mea ν :=
    Finset.sum_pos (fun s _ => mul_pos (hν.1 s) (hR _ s.2)) ⟨⟨r, hr⟩, Finset.mem_univ _⟩
  rw [ratio_def]
  refine ⟨div_pos hμ (Real.sqrt_pos.2 hv), ?_⟩
  rw [div_lt_one (Real.sqrt_pos.2 hv)]
  refine Real.lt_sqrt_of_sq_lt ?_
  -- the variance is positive
  have h1 : ∑ s, ν s * ((s : ℝ) - mea ν) ^ 2 = sec ν - mea ν ^ 2 := by
    have : ∀ s : {r // r ∈ R}, ν s * ((s : ℝ) - mea ν) ^ 2 =
        ν s * (s : ℝ) ^ 2 - 2 * mea ν * (ν s * s) + mea ν ^ 2 * ν s := fun s => by ring
    simp only [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hν.2]
    change sec ν - 2 * mea ν * mea ν + mea ν ^ 2 * 1 = _
    ring
  have h2 : 0 < ∑ s, ν s * ((s : ℝ) - mea ν) ^ 2 := by
    refine Finset.sum_pos' (fun s _ => mul_nonneg (hν.1 s).le (sq_nonneg _)) ?_
    by_cases h3 : r = mea ν
    · exact ⟨⟨r', hr'⟩, Finset.mem_univ _, mul_pos (hν.1 _)
        (sq_pos_iff.2 (fun h4 => hne (by simp only at h4; linarith)))⟩
    · exact ⟨⟨r, hr⟩, Finset.mem_univ _, mul_pos (hν.1 _) (sq_pos_iff.2 (sub_ne_zero.2 h3))⟩
  linarith

/-- The normalized price. -/
def bS (ν : {r // r ∈ R} → ℝ) (e : Tk R) : ℝ := (e.1 : ℝ) * sgn e.2 / √(sec ν)

/-- The remainder of the sign, normalized. -/
def aS (ν : {r // r ∈ R} → ℝ) (e : Tk R) : ℝ := (sgn e.2 - ratio ν * bS ν e) / √(1 - ratio ν ^ 2)

theorem sgn_sq (b : Bool) : sgn b * sgn b = 1 := by unfold sgn; split_ifs <;> norm_num

theorem bS_odd (ν : {r // r ∈ R} → ℝ) (r) : bS ν (r, false) = -bS ν (r, true) := by
  simp only [bS, sgn, ite_true, Bool.false_eq_true, ite_false]; ring

theorem aS_odd (ν : {r // r ∈ R} → ℝ) (r) : aS ν (r, false) = -aS ν (r, true) := by
  rw [aS, aS, bS_odd]; simp only [sgn, ite_true, Bool.false_eq_true, ite_false]; ring

theorem E1_sign_free (ν : {r // r ∈ R} → ℝ) (g : {r // r ∈ R} → ℝ) :
    E1 ν (fun e => g e.1) = ∑ r, ν r * g r := by
  rw [E1_eq]; exact Finset.sum_congr rfl fun r _ => by ring

section Facts

variable (hR : ∀ r ∈ R, 0 < r) (hcard : 2 ≤ R.card) {ν : {r // r ∈ R} → ℝ} (hν : FullLaw ν)
include hR hcard hν

theorem sig_pos : 0 < √(1 - ratio ν ^ 2) := by
  have := ratio_mem_Ioo R hR hcard ν hν
  exact Real.sqrt_pos.2 (by nlinarith [this.1, this.2])

theorem sgn_split (e : Tk R) : ratio ν * bS ν e + √(1 - ratio ν ^ 2) * aS ν e = sgn e.2 := by
  have := (sig_pos hR hcard hν).ne'
  rw [aS]; field_simp; ring

theorem E1_bb : E1 ν (fun e => bS ν e * bS ν e) = 1 := by
  have hv := sec_pos hR hcard hν
  have h1 : (fun e : Tk R => bS ν e * bS ν e) = fun e => (e.1 : ℝ) ^ 2 * (sec ν)⁻¹ := by
    funext e
    have h2 := Real.mul_self_sqrt hv.le
    have h3 := sgn_sq e.2
    have h4 : bS ν e * bS ν e = (e.1 : ℝ) ^ 2 * (sgn e.2 * sgn e.2) / (√(sec ν) * √(sec ν)) := by
      unfold bS; ring
    rw [h4, h2, h3, mul_one, div_eq_mul_inv]
  rw [h1, E1_sign_free ν fun r => (r : ℝ) ^ 2 * (sec ν)⁻¹]
  simp only [← mul_assoc, ← Finset.sum_mul]
  exact mul_inv_cancel₀ hv.ne'

theorem E1_bs : E1 ν (fun e => bS ν e * sgn e.2) = ratio ν := by
  have h1 : (fun e : Tk R => bS ν e * sgn e.2) = fun e => (e.1 : ℝ) * (√(sec ν))⁻¹ := by
    funext e
    have h3 := sgn_sq e.2
    have h4 : bS ν e * sgn e.2 = (e.1 : ℝ) * (sgn e.2 * sgn e.2) / √(sec ν) := by unfold bS; ring
    rw [h4, h3, mul_one, div_eq_mul_inv]
  rw [h1, E1_sign_free ν fun r => (r : ℝ) * (√(sec ν))⁻¹]
  simp only [← mul_assoc, ← Finset.sum_mul]
  rw [ratio_def, div_eq_mul_inv]; rfl

theorem E1_ba : E1 ν (fun e => bS ν e * aS ν e) = 0 := by
  have h1 : (fun e : Tk R => bS ν e * aS ν e) = fun e => (√(1 - ratio ν ^ 2))⁻¹ *
      (bS ν e * sgn e.2 + (-ratio ν) * (bS ν e * bS ν e)) := by
    funext e; unfold aS; ring
  rw [h1, E1_mul_left, E1_add, E1_mul_left, E1_bs hR hcard hν, E1_bb hR hcard hν]
  ring

theorem E1_aa : E1 ν (fun e => aS ν e * aS ν e) = 1 := by
  have hs := sig_pos hR hcard hν
  have hs2 : √(1 - ratio ν ^ 2) * √(1 - ratio ν ^ 2) = 1 - ratio ν ^ 2 :=
    Real.mul_self_sqrt (Real.sqrt_pos.1 hs).le
  have h1 : (fun e : Tk R => aS ν e * aS ν e) = fun e => (1 - ratio ν ^ 2)⁻¹ *
      (1 + ((-2 * ratio ν) * (bS ν e * sgn e.2) + ratio ν ^ 2 * (bS ν e * bS ν e))) := by
    funext e
    have h3 := sgn_sq e.2
    have h4 : aS ν e * aS ν e = (sgn e.2 * sgn e.2 + ((-2 * ratio ν) * (bS ν e * sgn e.2) +
        ratio ν ^ 2 * (bS ν e * bS ν e))) / (√(1 - ratio ν ^ 2) * √(1 - ratio ν ^ 2)) := by
      unfold aS; ring
    rw [h4, h3, hs2, div_eq_inv_mul]
  rw [h1, E1_mul_left, E1_add, E1_add, E1_mul_left, E1_mul_left, E1_bs hR hcard hν,
    E1_bb hR hcard hν, E1_const hν.isLaw]
  have h5 : 1 - ratio ν ^ 2 ≠ 0 := by rw [← hs2]; positivity
  rw [show 1 + (-2 * ratio ν * ratio ν + ratio ν ^ 2 * 1) = 1 - ratio ν ^ 2 by ring]
  exact inv_mul_cancel₀ h5

/-- The remainder is uncorrelated with the price. -/
theorem E1_ax : E1 ν (fun e => aS ν e * ((e.1 : ℝ) * sgn e.2)) = 0 := by
  have hv := Real.sqrt_pos.2 (sec_pos hR hcard hν)
  have h1 : (fun e : Tk R => aS ν e * ((e.1 : ℝ) * sgn e.2)) =
      fun e => √(sec ν) * (bS ν e * aS ν e) := by
    funext e; unfold bS; field_simp
  rw [h1, E1_mul_left, E1_ba hR hcard hν, mul_zero]

end Facts

theorem tendsto_E1 {νs : ℕ → {r // r ∈ R} → ℝ} {ν : {r // r ∈ R} → ℝ}
    (hlim : ∀ r, Tendsto (fun i => νs i r) atTop (𝓝 (ν r))) {φs : ℕ → Tk R → ℝ} {φ : Tk R → ℝ}
    (hφ : ∀ e, Tendsto (fun i => φs i e) atTop (𝓝 (φ e))) :
    Tendsto (fun i => E1 (νs i) (φs i)) atTop (𝓝 (E1 ν φ)) :=
  tendsto_finsetSum _ fun e _ => ((hlim e.1).mul_const _).mul (hφ e)

/-- Converging laws and converging odd scores that are orthonormal in the limit. -/
theorem exists_scores {νs : ℕ → {r // r ∈ R} → ℝ} {ν : {r // r ∈ R} → ℝ}
    (hlaw : ∀ i, IsLaw (νs i)) (hlim : ∀ r, Tendsto (fun i => νs i r) atTop (𝓝 (ν r)))
    {bs as : ℕ → Tk R → ℝ} {b a : Tk R → ℝ} (hb : ∀ e, Tendsto (fun i => bs i e) atTop (𝓝 (b e)))
    (ha : ∀ e, Tendsto (fun i => as i e) atTop (𝓝 (a e)))
    (ob : ∀ i r, bs i (r, false) = -bs i (r, true)) (oa : ∀ i r, as i (r, false) = -as i (r, true))
    (hbb : E1 ν (fun e => b e * b e) = 1) (haa : E1 ν (fun e => a e * a e) = 1)
    (hba : E1 ν (fun e => b e * a e) = 0) : ∃ κ : ℝ, 0 ≤ κ ∧ Scores νs bs as κ := by
  have hbd : ∀ {φs : ℕ → Tk R → ℝ} {φ : Tk R → ℝ},
      (∀ e, Tendsto (fun i => φs i e) atTop (𝓝 (φ e))) → ∃ κ : ℝ, 0 ≤ κ ∧ ∀ i e, |φs i e| ≤ κ := by
    intro φs φ hφ
    have h1 : ∀ e, ∃ κ : ℝ, ∀ i, |φs i e| ≤ κ := fun e => by
      obtain ⟨κ, hκ⟩ := (hφ e).abs.bddAbove_range
      exact ⟨κ, fun i => hκ ⟨i, rfl⟩⟩
    choose κ hκ using h1
    refine ⟨∑ e, |κ e|, Finset.sum_nonneg fun _ _ => abs_nonneg _, fun i e => ?_⟩
    exact ((hκ e i).trans (le_abs_self _)).trans
      (Finset.single_le_sum (f := fun e => |κ e|) (fun _ _ => abs_nonneg _) (Finset.mem_univ e))
  obtain ⟨κ₁, h1, h1'⟩ := hbd hb
  obtain ⟨κ₂, h2, h2'⟩ := hbd ha
  refine ⟨κ₁ + κ₂, by positivity, hlaw, ob, oa, fun i e => by linarith [h1' i e],
    fun i e => by linarith [h2' i e], ?_, ?_, ?_⟩
  · rw [← hbb]; exact tendsto_E1 hlim fun e => (hb e).mul (hb e)
  · rw [← haa]; exact tendsto_E1 hlim fun e => (ha e).mul (ha e)
  · rw [← hba]; exact tendsto_E1 hlim fun e => (hb e).mul (ha e)

theorem tendsto_ratio {νs : ℕ → {r // r ∈ R} → ℝ} {ν : {r // r ∈ R} → ℝ} (hv : 0 < sec ν)
    (hlim : ∀ r, Tendsto (fun i => νs i r) atTop (𝓝 (ν r))) :
    Tendsto (fun i => sec (νs i)) atTop (𝓝 (sec ν)) ∧
      Tendsto (fun i => ratio (νs i)) atTop (𝓝 (ratio ν)) := by
  have h1 : Tendsto (fun i => sec (νs i)) atTop (𝓝 (sec ν)) :=
    tendsto_finsetSum _ fun r _ => (hlim r).mul_const _
  have h2 : Tendsto (fun i => mea (νs i)) atTop (𝓝 (mea ν)) :=
    tendsto_finsetSum _ fun r _ => (hlim r).mul_const _
  exact ⟨h1, h2.div h1.sqrt (Real.sqrt_pos.2 hv).ne'⟩

end MartingalePowerUnknownTickSizesSynthesis
