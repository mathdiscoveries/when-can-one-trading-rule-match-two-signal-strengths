/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module


public import MartingalePowerUnknownTickSizesSynthesis.Moves

/-!
# The first-order gain of a threshold payoff

Let `ρ ≥ 0` and `a ≥ 0`. Trading a coordinate direction from a time `s < 1` on an event `E` of the past
gains at least `ρ √(1 - s) κ κ' P(E)`. Here `κ ≥ 0` bounds the slope of the weight in that direction
from below on `E`, and `κ' ≥ 0` bounds the function `tilt` of the conditional mean from below on `E`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace MartingalePowerUnknownTickSizesSynthesis

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

/-- The mean of the standard normal variable on the threshold event. -/
def tilt (c : ℝ) : ℝ := ∫ x, thr c x * x ∂γ

theorem integrable_id_gamma : Integrable (fun x : ℝ => x) γ :=
  (memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable le_rfl

theorem tilt_ge {c : ℝ} (h0 : 0 < c) (h1 : c < 1) : 1 - Phi (|cut c| + 1) ≤ tilt c := by
  set k := cut c with hk
  have e : ∀ x, thr c x = if k < x then 1 else 0 := thr_eq h0 h1
  have hm : Measurable fun x => thr c x := measurable_thr.comp (measurable_const.prodMk measurable_id)
  have hi : Integrable (fun x => thr c x * x) γ := by
    refine integrable_id_gamma.mono (hm.mul measurable_id).aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    rw [norm_mul]
    have := thr_unit c x
    exact mul_le_of_le_one_left (norm_nonneg _) (by
      rw [Real.norm_eq_abs, abs_of_nonneg this.1]; exact this.2)
  have hind : ∀ S : Set ℝ, MeasurableSet S → Integrable (S.indicator (1 : ℝ → ℝ)) γ := fun S hS =>
    (integrable_const (1 : ℝ)).indicator hS
  rcases le_total 0 k with hk0 | hk0
  · rw [abs_of_nonneg hk0, ← real_Ioi, ← integral_indicator_one measurableSet_Ioi]
    refine integral_mono (hind _ measurableSet_Ioi) hi fun x => ?_
    simp only [e]
    by_cases hx : k + 1 < x
    · rw [Set.indicator_of_mem (show x ∈ Set.Ioi (k + 1) from hx),
        ite_eq_left (show k < x by linarith)]
      simp only [Pi.one_apply]; linarith
    · rw [Set.indicator_of_notMem (show x ∉ Set.Ioi (k + 1) from hx)]
      split_ifs with h2
      · linarith
      · simp
  · rw [abs_of_nonpos hk0, show 1 - Phi (-k + 1) = Phi (k - 1) by
      rw [show k - 1 = -(-k + 1) by ring, Phi_neg]]
    have h2 : Phi (k - 1) = ∫ x, (Set.Ioi (k - 1))ᶜ.indicator (1 : ℝ → ℝ) x ∂γ := by
      rw [integral_indicator_one measurableSet_Ioi.compl, probReal_compl_eq_one_sub
        measurableSet_Ioi, real_Ioi]; ring
    have h3 : tilt c = ∫ x, (thr c x * x - x) ∂γ := by
      rw [integral_sub hi integrable_id_gamma, tilt]
      have : ∫ x, x ∂γ = 0 := integral_id_gaussianReal
      rw [this, sub_zero]
    rw [h2, h3]
    refine integral_mono (hind _ measurableSet_Ioi.compl) (hi.sub integrable_id_gamma) fun x => ?_
    simp only [e]
    by_cases hx : k - 1 < x
    · rw [Set.indicator_of_notMem (by simpa using hx)]
      split_ifs with h2
      · simp
      · simp only [zero_mul, zero_sub]; linarith
    · rw [Set.indicator_of_mem (by simpa using hx), ite_eq_right (by linarith)]
      simp only [Pi.one_apply, zero_mul, zero_sub]; linarith

theorem measurable_tilt : Measurable tilt := by
  have : StronglyMeasurable (Function.uncurry fun (c x : ℝ) => thr c x * x) :=
    (measurable_thr.mul measurable_snd).stronglyMeasurable
  exact this.integral_prod_right.measurable

theorem tilt_nonneg {c : ℝ} (h0 : 0 ≤ c) (h1 : c ≤ 1) : 0 ≤ tilt c := by
  rcases h0.eq_or_lt with rfl | h0
  · simp [tilt, thr, not_le.2 (zero_lt_one' ℝ)]
  rcases h1.eq_or_lt with rfl | h1
  · have : ∫ x, x ∂γ = 0 := integral_id_gaussianReal
    simp [tilt, thr, this]
  · exact le_trans (by linarith [Phi_lt_one (|cut c| + 1)]) (tilt_ge h0 h1)

theorem exists_tilt_bound {ε : ℝ} (h0 : 0 < ε) : ∃ κ > 0, ∀ c, ε ≤ c → c ≤ 1 - ε → κ ≤ tilt c := by
  refine ⟨1 - Phi (max |cut ε| |cut (1 - ε)| + 1), by linarith [Phi_lt_one (max |cut ε| |cut (1 - ε)| + 1)],
    fun c h1 h2 => ?_⟩
  refine le_trans (sub_le_sub_left (Phi_mono ?_) 1) (tilt_ge (by linarith) (by linarith))
  have h3 : cut c ≤ cut ε := PhiInv_monotoneOn ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
    (by linarith)
  have h4 : cut (1 - ε) ≤ cut c := PhiInv_monotoneOn ⟨by linarith, by linarith⟩
    ⟨by linarith, by linarith⟩ (by linarith)
  gcongr
  rw [abs_le]
  constructor
  · have := neg_abs_le (cut (1 - ε)); have := le_max_right |cut ε| |cut (1 - ε)|; linarith
  · have := le_abs_self (cut ε); have := le_max_left |cut ε| |cut (1 - ε)|; linarith

variable {D : ℕ}

theorem cosh_tangent (x y : ℝ) : Real.cosh x + y * Real.sinh x ≤ Real.cosh (x + y) := by
  have h1 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp y) (Real.exp_pos x).le
  have h2 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-y)) (Real.exp_pos (-x)).le
  rw [← Real.exp_add] at h1 h2
  rw [Real.cosh_eq, Real.cosh_eq, Real.sinh_eq, neg_add]
  linarith

/-- The derivative of the weight in the coordinate `i`. -/
def sl (a : ℝ) (i : Fin D) (z : Fin D → ℝ) : ℝ :=
  a * Real.sinh (a * z i) * ∏ j ∈ Finset.univ.erase i, Real.cosh (a * z j)

theorem ch_tangent (a σ t : ℝ) (i : Fin D) (z : Fin D → ℝ) :
    ch a z + t * (σ * sl a i z) ≤ ch a fun j => z j + t * (Pi.single i σ : Fin D → ℝ) j := by
  have h1 : ch a z = Real.cosh (a * z i) * ∏ j ∈ Finset.univ.erase i, Real.cosh (a * z j) :=
    (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm
  have h2 : ch a (fun j => z j + t * (Pi.single i σ : Fin D → ℝ) j) =
      Real.cosh (a * z i + a * t * σ) * ∏ j ∈ Finset.univ.erase i, Real.cosh (a * z j) := by
    rw [ch, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Pi.single_eq_same]
    congr 1
    · congr 1; ring
    · refine Finset.prod_congr rfl fun j hj => ?_
      rw [Pi.single_eq_of_ne (Finset.ne_of_mem_erase hj)]; simp
  have h3 : 0 ≤ ∏ j ∈ Finset.univ.erase i, Real.cosh (a * z j) :=
    Finset.prod_nonneg fun j _ => (Real.cosh_pos _).le
  have h4 := mul_le_mul_of_nonneg_right (cosh_tangent (a * z i) (a * t * σ)) h3
  rw [h1, h2, sl]
  linarith

theorem abs_sl_le {a : ℝ} (ha : 0 ≤ a) (i : Fin D) (z : Fin D → ℝ) : |sl a i z| ≤ a * ch a z := by
  have h1 : ch a z = Real.cosh (a * z i) * ∏ j ∈ Finset.univ.erase i, Real.cosh (a * z j) :=
    (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm
  have h3 : 0 ≤ ∏ j ∈ Finset.univ.erase i, Real.cosh (a * z j) :=
    Finset.prod_nonneg fun j _ => (Real.cosh_pos _).le
  have h4 : |Real.sinh (a * z i)| ≤ Real.cosh (a * z i) := by
    rw [Real.abs_sinh, ← Real.cosh_abs]; exact (Real.sinh_lt_cosh _).le
  rw [sl, h1, abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg h3, mul_assoc]
  gcongr

theorem sl_ge {a₀ a δ σ : ℝ} (h0 : 0 < a₀) (h1 : a₀ ≤ a) (hδ : 0 < δ) (hσ : σ = 1 ∨ σ = -1)
    (i : Fin D) {z : Fin D → ℝ} (hz : δ ≤ σ * z i) : a₀ * Real.sinh (a₀ * δ) ≤ σ * sl a i z := by
  have h2 : σ * Real.sinh (a * z i) = Real.sinh (a * (σ * z i)) := by
    rcases hσ with rfl | rfl
    · simp
    · rw [show a * (-1 * z i) = -(a * z i) by ring, Real.sinh_neg]; ring
  have h3 : (1 : ℝ) ≤ ∏ j ∈ Finset.univ.erase i, Real.cosh (a * z j) :=
    Finset.one_le_prod₀ fun _ _ => Real.one_le_cosh _
  have h4 : 0 ≤ Real.sinh (a₀ * δ) := Real.sinh_nonneg_iff.2 (by positivity)
  have h5 : Real.sinh (a₀ * δ) ≤ Real.sinh (a * (σ * z i)) := by
    rw [Real.sinh_le_sinh]
    exact mul_le_mul h1 hz hδ.le (h0.le.trans h1)
  calc a₀ * Real.sinh (a₀ * δ) ≤ a * Real.sinh (a * (σ * z i)) :=
        mul_le_mul h1 h5 h4 (h0.le.trans h1)
    _ ≤ a * Real.sinh (a * (σ * z i)) * ∏ j ∈ Finset.univ.erase i, Real.cosh (a * z j) :=
        le_mul_of_one_le_right (mul_nonneg (h0.le.trans h1) (h4.trans h5)) h3
    _ = σ * sl a i z := by rw [sl, ← h2]; ring

theorem measurable_sl (a : ℝ) (i : Fin D) : Measurable (sl a i) := by
  unfold sl; fun_prop

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {B A : Fin D → ℝ≥0 → Ω → ℝ}
  {α : ℝ} (h : IsBrownianFamily (Sum.elim B A) P)
include h

/-- The gain of the threshold payoff over its starting value. -/
theorem first_order_gain {ρ a : ℝ} (hρ : 0 ≤ ρ) (ha : 0 ≤ a) {F : Ω → ℝ}
    (hF : IsBrownianPayoff P B A α F) {s : ℝ≥0} (hs : s < 1) (i : Fin D) {σ : ℝ}
    (hσ : σ = 1 ∨ σ = -1) {E : Set Ω} (hE : MeasurableSet[past (Sum.elim B A) s] E)
    {κ κ' : ℝ} (hκ : 0 ≤ κ) (hκ' : 0 ≤ κ')
    (hsl : ∀ ω ∈ E, κ ≤ σ * sl a i (evid B A ρ s ω))
    (htl : ∀ ω ∈ E, κ' ≤ tilt (cm P B A s F ω)) :
    ∫ ω, E.indicator 1 ω * F ω * ch a (evid B A ρ s ω) ∂P +
        ρ * √(1 - (s : ℝ)) * (κ * κ' * P.real E) ≤
      ∫ ω, E.indicator 1 ω * Yt P B A s F (Pi.single i σ) ω * ch a (evid B A ρ 1 ω) ∂P := by
  have : IsProbabilityMeasure P := h.independent.isProbabilityMeasure
  have hr := one_sub_pos hs
  have he : ∑ j, (Pi.single i σ : Fin D → ℝ) j ^ 2 = 1 := by
    rw [Finset.sum_eq_single i]
    · rw [Pi.single_eq_same]; rcases hσ with rfl | rfl <;> norm_num
    · intro j _ hj; rw [Pi.single_eq_of_ne hj]; norm_num
    · simp
  refine le_trans ?_ (threshold_gain h ρ a F hs.le he hE)
  set e : Fin D → ℝ := Pi.single i σ with hedef
  set Y := Yt P B A s F e with hY
  have hY2 : MemLp Y 2 P := memLp_Yt h e
  have hF2 : MemLp F 2 P := hF.memLp h
  have c2 : MemLp (fun ω => ch a (evid B A ρ s ω)) 2 P := memLp_ch_evid h ρ s a ENNReal.ofNat_ne_top
  have mz : Measurable[past (Sum.elim B A) s] (evid B A ρ s) :=
    measurable_past_evid (B := B) (A := A) (t := s) (s := s) ρ le_rfl
  have mch : Measurable (ch a : (Fin D → ℝ) → ℝ) :=
    (continuous_ch.comp (Continuous.prodMk_right a)).measurable
  -- the starting value
  have e1 : ∫ ω, E.indicator 1 ω * F ω * ch a (evid B A ρ s ω) ∂P =
      ∫ ω, E.indicator 1 ω * Y ω * ch a (evid B A ρ s ω) ∂P := by
    have h1 := integral_Yt h hF hs he (H := fun ω => E.indicator 1 ω * ch a (evid B A ρ s ω))
      ((measurable_ind h hE).mul (mch.comp mz)) (memLp_ind_mul h hE c2)
    calc _ = ∫ ω, E.indicator 1 ω * ch a (evid B A ρ s ω) * F ω ∂P :=
          integral_congr_ae (Eventually.of_forall fun ω => by ring)
      _ = _ := h1.symm
      _ = _ := integral_congr_ae (Eventually.of_forall fun ω => by simp only [hY]; ring)
  -- the linear term
  have mS : Measurable[past (Sum.elim B A) s] fun ω =>
      E.indicator (1 : Ω → ℝ) ω * (σ * sl a i (evid B A ρ s ω)) :=
    (measurable_ind h hE).mul (((measurable_sl a i).comp mz).const_mul σ)
  have s2 : MemLp (fun ω => σ * sl a i (evid B A ρ s ω)) 2 P := by
    refine MemLp.mono (c2.const_mul a) (((measurable_sl a i).comp (mz.mono (h.past_le s)
      le_rfl)).const_mul σ).aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg (mul_nonneg ha (ch_pos _ _).le)]
    have : |σ| = 1 := by rcases hσ with rfl | rfl <;> simp
    rw [this, one_mul]; exact abs_sl_le ha i _
  have S2 := memLp_ind_mul h hE s2
  have d2 : MemLp (dB B A s e) 2 P := h.memLp _ ENNReal.ofNat_ne_top
  have hlin : ∫ ω, E.indicator 1 ω * (σ * sl a i (evid B A ρ s ω)) * (Y ω * dB B A s e ω) ∂P =
      √(1 - (s : ℝ)) *
        ∫ ω, E.indicator 1 ω * (σ * sl a i (evid B A ρ s ω)) * tilt (cm P B A s F ω) ∂P := by
    have mX : Measurable[past (Sum.elim B A) s] fun ω =>
        (E.indicator (1 : Ω → ℝ) ω * (σ * sl a i (evid B A ρ s ω)), cm P B A s F ω) :=
      mS.prodMk (measurable_cm s F)
    have mY : Measurable[fut (Sum.elim B A) Set.univ s] fun ω => dB B A s e ω / √(1 - (s : ℝ)) :=
      (measurable_fut_dC e 0 hs.le).div_const _
    have mΨ : Measurable fun p : (ℝ × ℝ) × ℝ => p.1.1 * (thr p.1.2 p.2 * p.2) :=
      (measurable_fst.comp measurable_fst).mul
        ((measurable_thr.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)).mul
          measurable_snd)
    have hYd : MemLp (fun ω => Y ω * (dB B A s e ω / √(1 - (s : ℝ)))) 2 P := by
      refine memLp_bdd_mul (C := 1) hY2.aestronglyMeasurable (fun ω => ?_)
        (by simpa only [div_eq_mul_inv] using d2.mul_const _)
      have := thr_unit (cm P B A s F ω) (dB B A s e ω / √(1 - (s : ℝ)))
      rw [hY, Yt, abs_of_nonneg this.1]; exact this.2
    have h1 := integral_indep_prod (h.indep_past_fut s) (h.past_le s) (h.fut_le _ _) mX mY mΨ
      (integrable_mul' S2 hYd)
    rw [map_dB h hs he] at h1
    have h2 : √(1 - (s : ℝ)) ≠ 0 := (Real.sqrt_pos.2 hr).ne'
    rw [← integral_const_mul]
    calc _ = √(1 - (s : ℝ)) * ∫ ω, E.indicator 1 ω * (σ * sl a i (evid B A ρ s ω)) *
          (Y ω * (dB B A s e ω / √(1 - (s : ℝ)))) ∂P := by
          rw [← integral_const_mul]
          refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
          simp only; field_simp
      _ = √(1 - (s : ℝ)) * _ := congrArg _ h1
      _ = _ := by
          rw [← integral_const_mul]
          refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
          simp only [integral_const_mul, tilt]
  have htlm : ∫ ω, E.indicator 1 ω * (σ * sl a i (evid B A ρ s ω)) * tilt (cm P B A s F ω) ∂P ≥
      κ * κ' * P.real E := by
    have t1 : ∀ᵐ ω ∂P, 0 ≤ tilt (cm P B A s F ω) ∧ tilt (cm P B A s F ω) ≤ ∫ x, |x| ∂γ := by
      filter_upwards [cm_unit h hF s] with ω hω
      refine ⟨tilt_nonneg hω.1 hω.2, ?_⟩
      refine (le_abs_self _).trans (abs_integral_le_integral_abs.trans ?_)
      refine integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
        integrable_id_gamma.abs (Eventually.of_forall fun x => ?_)
      have := thr_unit (cm P B A s F ω) x
      simp only [abs_mul, abs_of_nonneg this.1]
      exact mul_le_of_le_one_left (abs_nonneg _) this.2
    have mt : Measurable fun ω => tilt (cm P B A s F ω) :=
      measurable_tilt.comp ((measurable_cm s F).mono (h.past_le s) le_rfl)
    have t2 : MemLp (fun ω => tilt (cm P B A s F ω)) 2 P :=
      MemLp.of_bound mt.aestronglyMeasurable (∫ x, |x| ∂γ) (t1.mono fun ω hω => by
        rw [Real.norm_eq_abs, abs_of_nonneg hω.1]; exact hω.2)
    have mE := h.past_le s _ hE
    have : κ * κ' * P.real E = ∫ ω, E.indicator (fun _ => κ * κ') ω ∂P := by
      rw [integral_indicator_const _ mE, smul_eq_mul, mul_comm]
    rw [this, ge_iff_le]
    refine integral_mono_ae ((integrable_const _).indicator mE) (integrable_mul' S2 t2) ?_
    refine Eventually.of_forall fun ω => ?_
    by_cases hω : ω ∈ E
    · simp only [Set.indicator_of_mem hω, Pi.one_apply, one_mul]
      exact mul_le_mul (hsl ω hω) (htl ω hω) hκ' (hκ.trans (hsl ω hω))
    · simp only [Set.indicator_of_notMem hω, zero_mul, le_refl]
  -- the tangent inequality
  have i1 := integrable_mul' (memLp_ind_mul h hE hY2) c2
  have hYb : ∀ ω, |Y ω| ≤ 1 := fun ω => by
    have := thr_unit (cm P B A s F ω) (dB B A s e ω / √(1 - (s : ℝ)))
    rw [hY, Yt, abs_of_nonneg this.1]; exact this.2
  have i2 := (integrable_mul' S2 (memLp_bdd_mul hY2.aestronglyMeasurable hYb d2)).const_mul ρ
  have i3 := integrable_mul' (memLp_ind_mul h hE hY2)
    (memLp_ch_zdir h ρ s e a (p := 2) ENNReal.ofNat_ne_top)
  have h5 : ∫ ω, (E.indicator 1 ω * Y ω * ch a (evid B A ρ s ω) +
      ρ * (E.indicator 1 ω * (σ * sl a i (evid B A ρ s ω)) * (Y ω * dB B A s e ω))) ∂P ≤
      ∫ ω, E.indicator 1 ω * Y ω * ch a (zdir B A ρ s e ω) ∂P := by
    refine integral_mono (i1.add i2) i3 fun ω => ?_
    have h6 := ch_tangent a σ (ρ * dB B A s e ω) i (evid B A ρ s ω)
    have h7 : 0 ≤ E.indicator (1 : Ω → ℝ) ω * Y ω := mul_nonneg (ind_unit h E ω).1 (thr_unit _ _).1
    have h8 := mul_le_mul_of_nonneg_left h6 h7
    refine le_trans (le_of_eq ?_) h8
    simp only [Pi.add_apply]; ring
  rw [integral_add i1 i2, integral_const_mul, hlin] at h5
  rw [e1]
  have h9 : 0 ≤ ρ * √(1 - (s : ℝ)) := mul_nonneg hρ (Real.sqrt_nonneg _)
  have h10 := mul_le_mul_of_nonneg_left (ge_iff_le.1 htlm) h9
  linarith

end MartingalePowerUnknownTickSizesSynthesis
