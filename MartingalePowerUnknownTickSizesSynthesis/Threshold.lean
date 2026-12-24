/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module


public import MartingalePowerUnknownTickSizesSynthesis.Incr

/-!
# Threshold payoffs and their gain
-/

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace MartingalePowerUnknownTickSizesSynthesis

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

/-- For `0 ≤ c ≤ 1`, the threshold payoff with mean `c` as a function of a standard normal variable.
It is `0` for `c < 0` and `1` for `c > 1`. -/
def thr (c x : ℝ) : ℝ := if 1 ≤ c then 1 else if 0 < c ∧ cut' c < x then 1 else 0

theorem thr_unit (c x : ℝ) : 0 ≤ thr c x ∧ thr c x ≤ 1 := by
  unfold thr; split_ifs <;> norm_num

theorem measurable_thr : Measurable fun p : ℝ × ℝ => thr p.1 p.2 := by
  unfold thr
  refine Measurable.ite (measurableSet_le measurable_const measurable_fst) measurable_const ?_
  refine Measurable.ite ?_ measurable_const measurable_const
  exact (measurableSet_lt measurable_const measurable_fst).inter
    (measurableSet_lt (measurable_cut'.comp measurable_fst) measurable_snd)

theorem thr_eq {c : ℝ} (h0 : 0 < c) (h1 : c < 1) (x : ℝ) : thr c x = if cut c < x then 1 else 0 := by
  have h2 : cut' c = cut c := by
    rw [cut', ite_eq_left]; exact ⟨h0, h1⟩
  rw [thr, ite_eq_right (not_le.2 h1), h2]
  simp [h0]

theorem integral_thr {c : ℝ} (h0 : 0 ≤ c) (h1 : c ≤ 1) : ∫ x, thr c x ∂γ = c := by
  rcases h1.eq_or_lt with rfl | h1
  · simp [thr]
  rcases h0.eq_or_lt with rfl | h0
  · simp [thr]
  have e : (fun x => thr c x) = (Set.Ioi (cut c)).indicator 1 := by
    ext x; rw [thr_eq h0 h1]; by_cases hx : cut c < x <;> simp [hx]
  rw [e, integral_indicator_one measurableSet_Ioi, real_Ioi_cut h0 h1]

variable {D : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {B A : Fin D → ℝ≥0 → Ω → ℝ}
  {α : ℝ}

/-- The increment of `B` in the direction `e` over `[s, 1]`. -/
def dB (B A : Fin D → ℝ≥0 → Ω → ℝ) (s : ℝ≥0) (e : Fin D → ℝ) (ω : Ω) : ℝ :=
  lin (Sum.elim B A) (dC e 0 s) ω

theorem dB_eq (s : ℝ≥0) (e : Fin D → ℝ) (ω : Ω) :
    dB B A s e ω = ∑ i, e i * (B i 1 ω - B i s ω) := by
  rw [dB, lin_dC]; simp

/-- The conditional mean given the past up to time `s`. -/
def cm (P : Measure Ω) (B A : Fin D → ℝ≥0 → Ω → ℝ) (s : ℝ≥0) (F : Ω → ℝ) : Ω → ℝ :=
  P[F | past (Sum.elim B A) s]

theorem measurable_cm (s : ℝ≥0) (F : Ω → ℝ) : Measurable[past (Sum.elim B A) s] (cm P B A s F) :=
  stronglyMeasurable_condExp.measurable

/-- The threshold payoff that starts from the conditional mean of `F` at time `s` and trades in the
direction `e`. -/
def Yt (P : Measure Ω) (B A : Fin D → ℝ≥0 → Ω → ℝ) (s : ℝ≥0) (F : Ω → ℝ) (e : Fin D → ℝ) (ω : Ω) :
    ℝ := thr (cm P B A s F ω) (dB B A s e ω / √(1 - (s : ℝ)))

variable (h : IsBrownianFamily (Sum.elim B A) P)
include h

theorem cm_unit {F : Ω → ℝ} (hF : IsBrownianPayoff P B A α F) (s : ℝ≥0) :
    ∀ᵐ ω ∂P, 0 ≤ cm P B A s F ω ∧ cm P B A s F ω ≤ 1 := by
  have : IsProbabilityMeasure P := h.independent.isProbabilityMeasure
  have hle := h.past_le s
  have hFi : Integrable F P := (hF.memLp h (p := 2)).integrable (by norm_num)
  have h1 : 0 ≤ᵐ[P] cm P B A s F := condExp_nonneg (hF.1.mono fun ω hω => hω.1)
  have h2 : cm P B A s F ≤ᵐ[P] P[fun _ => (1 : ℝ) | past (Sum.elim B A) s] :=
    condExp_mono hFi (integrable_const _) (hF.1.mono fun ω hω => hω.2)
  rw [condExp_const hle] at h2
  filter_upwards [h1, h2] with ω h3 h4 using ⟨h3, h4⟩

theorem memLp_cm {F : Ω → ℝ} (hF : IsBrownianPayoff P B A α F) (s : ℝ≥0) {p : ℝ≥0∞} :
    MemLp (cm P B A s F) p P := by
  have : IsProbabilityMeasure P := h.independent.isProbabilityMeasure
  exact memLp_of_unit ((measurable_cm s F).mono (h.past_le s) le_rfl).aestronglyMeasurable
    (cm_unit h hF s)

/-- Against a function of the past, a payoff may be replaced by its conditional mean. -/
theorem integral_mul_cm {F H : Ω → ℝ} (hF : MemLp F 2 P) {s : ℝ≥0}
    (hH : Measurable[past (Sum.elim B A) s] H) (hH2 : MemLp H 2 P) :
    ∫ ω, H ω * cm P B A s F ω ∂P = ∫ ω, H ω * F ω ∂P := by
  have : IsProbabilityMeasure P := h.independent.isProbabilityMeasure
  have h1 := condExp_mul_of_aestronglyMeasurable_left hH.stronglyMeasurable.aestronglyMeasurable
    (integrable_mul' hH2 hF) (hF.integrable (by norm_num))
  have h2 := integral_condExp (μ := P) (f := fun ω => H ω * F ω) (h.past_le s)
  rw [← h2]
  exact integral_congr_ae (h1.symm.trans (by rfl))

theorem map_dB {s : ℝ≥0} (hs : s < 1) {e : Fin D → ℝ} (he : ∑ i, e i ^ 2 = 1) :
    P.map (fun ω => dB B A s e ω / √(1 - (s : ℝ))) = γ := by
  have hr : 0 < 1 - (s : ℝ) := by have : (s : ℝ) < 1 := by exact_mod_cast hs
                                  linarith
  have h1 := h.hasLaw_lin (dC e 0 s)
  rw [covC_dC _ _ _ _ hs.le] at h1
  have h2 : (∑ i, e i * e i + ∑ i, (0 : Fin D → ℝ) i * (0 : Fin D → ℝ) i) * (1 - (s : ℝ)) =
      1 - (s : ℝ) := by
    simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero]
    rw [show ∑ i, e i * e i = ∑ i, e i ^ 2 from Finset.sum_congr rfl fun i _ => (sq _).symm, he,
      one_mul]
  rw [h2] at h1
  have h3 : P.map (fun ω => dB B A s e ω / √(1 - (s : ℝ))) =
      (P.map (lin (Sum.elim B A) (dC e 0 s))).map fun x => x / √(1 - (s : ℝ)) := by
    rw [Measure.map_map (by fun_prop) (h.measurable_lin _)]; rfl
  rw [h3, h1.map_eq, gaussianReal_map_div_const]
  congr 1
  · simp
  · ext
    simp only [NNReal.coe_div, NNReal.coe_mk, NNReal.coe_one]
    rw [Real.coe_toNNReal _ hr.le, Real.sq_sqrt hr.le, div_self hr.ne']

theorem integral_Yt {F : Ω → ℝ} (hF : IsBrownianPayoff P B A α F) {s : ℝ≥0} (hs : s < 1)
    {e : Fin D → ℝ} (he : ∑ i, e i ^ 2 = 1) {H : Ω → ℝ} (hH : Measurable[past (Sum.elim B A) s] H)
    (hH2 : MemLp H 2 P) :
    ∫ ω, H ω * Yt P B A s F e ω ∂P = ∫ ω, H ω * F ω ∂P := by
  have : IsProbabilityMeasure P := h.independent.isProbabilityMeasure
  have hF2 : MemLp F 2 P := hF.memLp h
  rw [← integral_mul_cm h hF2 hH hH2]
  have mX : Measurable[past (Sum.elim B A) s] fun ω => (H ω, cm P B A s F ω) :=
    hH.prodMk (measurable_cm s F)
  have mY : Measurable[fut (Sum.elim B A) Set.univ s] fun ω => dB B A s e ω / √(1 - (s : ℝ)) :=
    (measurable_fut_dC e 0 hs.le).div_const _
  have mΨ : Measurable fun p : (ℝ × ℝ) × ℝ => p.1.1 * thr p.1.2 p.2 :=
    (measurable_fst.comp measurable_fst).mul
      (measurable_thr.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  have hYm : Measurable (Yt P B A s F e) := measurable_thr.comp
    (((measurable_cm s F).mono (h.past_le s) le_rfl).prodMk (mY.mono (h.fut_le _ _) le_rfl))
  have hY2 : MemLp (Yt P B A s F e) 2 P := memLp_of_unit hYm.aestronglyMeasurable
    (Eventually.of_forall fun ω => thr_unit _ _)
  have h1 := integral_indep_prod (h.indep_past_fut s) (h.past_le s) (h.fut_le _ _) mX mY mΨ
    (integrable_mul' hH2 hY2)
  rw [map_dB h hs he] at h1
  refine h1.trans (integral_congr_ae ((cm_unit h hF s).mono fun ω hω => ?_))
  show ∫ y, H ω * thr (cm P B A s F ω) y ∂γ = _
  rw [integral_const_mul, integral_thr hω.1 hω.2]

/-- Trading in the direction `e` from time `s` on an event of the past gives a payoff. -/
theorem splice_thr {F : Ω → ℝ} (hF : IsBrownianPayoff P B A α F) {s : ℝ≥0} (hs : s < 1)
    {e : Fin D → ℝ} (he : ∑ i, e i ^ 2 = 1) {E : Set Ω}
    (hE : MeasurableSet[past (Sum.elim B A) s] E) :
    IsBrownianPayoff P B A α fun ω => F ω + E.indicator 1 ω * (Yt P B A s F e ω - F ω) := by
  have : IsProbabilityMeasure P := h.independent.isProbabilityMeasure
  have mE : Measurable[past (Sum.elim B A) s] (E.indicator (1 : Ω → ℝ)) :=
    Measurable.indicator (m := past (Sum.elim B A) s)
      (@measurable_const _ _ _ (past (Sum.elim B A) s) 1) hE
  have bE : ∀ ω, |E.indicator (1 : Ω → ℝ) ω| ≤ 1 := fun ω => by
    by_cases hω : ω ∈ E <;> simp [hω]
  refine splice h hF hs.le hE (fun ω => thr_unit _ _) ?_ ?_ fun H hH hH2 => ?_
  · exact measurable_thr.comp (((measurable_cm s F).mono (past_mono hs.le) le_rfl).prodMk
      ((measurable_past_dC e 0 hs.le).div_const _))
  · exact measurable_thr.comp (((measurable_cm s F).mono le_sup_left le_rfl).prodMk
      (((measurable_futB_dC e hs.le).mono le_sup_right le_rfl).div_const _))
  · exact integral_Yt h hF hs he (mE.mul hH)
      (memLp_bdd_mul (mE.mono (h.past_le s) le_rfl).aestronglyMeasurable bE hH2)

end MartingalePowerUnknownTickSizesSynthesis
