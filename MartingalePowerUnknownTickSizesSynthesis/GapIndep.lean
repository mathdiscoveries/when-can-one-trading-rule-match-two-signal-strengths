/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module


public import MartingalePowerUnknownTickSizesSynthesis.GapTail

/-!
# Later increments of a coordinate family integrate only that family

Let `s ≤ 1`. A bounded function of the past up to time `s`, times a centred square-integrable
function of the later increments of some coordinates that is decided by time one, is an integral
against those coordinates. So under a payoff the increments of `A` between `s` and one keep their
law.
-/

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace MartingalePowerUnknownTickSizesSynthesis

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

section General

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {ι : Type*} {W : ι → ℝ≥0 → Ω → ℝ}
  [Fintype ι] [DecidableEq ι]

theorem trigOrth_past_mul_fut (h : IsBrownianFamily W P) {S : Set ι} {s : ℝ≥0}
    {H Q : Ω → ℝ} (hH : Measurable[past W s] H) {C : ℝ} (hC : ∀ ω, |H ω| ≤ C)
    (hQ : Measurable[fut W S s] Q) (hQ2 : MemLp Q 2 P) (h0 : ∫ ω, Q ω ∂P = 0) {i : ι}
    (hi : i ∉ S) : TrigOrth P W i fun ω => H ω * Q ω := by
  have : IsProbabilityMeasure P := h.independent.isProbabilityMeasure
  have hHm := (hH.mono (h.past_le s) le_rfl).aestronglyMeasurable (μ := P)
  have hX2 : MemLp (fun ω => H ω * Q ω) 2 P := memLp_bdd_mul hHm hC hQ2
  intro c φ a b hab hb hc
  have mcos : Measurable[past W a] fun ω => Real.cos (φ + lin W c ω) := measurable_past_cos φ hc
  have before : ∀ a' b' : ℝ≥0, a ≤ a' → a' ≤ b' → b' ≤ s →
      ∫ ω, H ω * Q ω * (Real.cos (φ + lin W c ω) * (W i b' ω - W i a' ω)) ∂P = 0 := by
    intro a' b' h1 h2 h3
    have mT : Measurable[past W s] fun ω =>
        H ω * (Real.cos (φ + lin W c ω) * (W i b' ω - W i a' ω)) :=
      hH.mul ((mcos.mono (past_mono (h1.trans (h2.trans h3))) le_rfl).mul
        ((measurable_past i h3).sub (measurable_past i (h2.trans h3))))
    have := integral_mul_of_indep (indep_of_indep_of_le_left (h.indep_past_fut s) le_rfl)
      (h.past_le s) (h.fut_le _ _) mT (hQ.mono (by
        refine iSup_le fun p => ?_
        exact le_iSup (fun p : (↥(Set.univ : Set ι)) × Set.Ici s => MeasurableSpace.comap
          (fun ω => W p.1 p.2 ω - W p.1 s ω) inferInstance) (⟨p.1.1, trivial⟩, p.2)) le_rfl)
    rw [h0, mul_zero] at this
    rw [← this]
    exact integral_congr_ae (Eventually.of_forall fun ω => by simp only; ring)
  have after : ∀ a' b' : ℝ≥0, a ≤ a' → s ≤ a' → a' ≤ b' →
      ∫ ω, H ω * Q ω * (Real.cos (φ + lin W c ω) * (W i b' ω - W i a' ω)) ∂P = 0 := by
    intro a' b' h1 h2 h3
    have m1 : Measurable[past W a' ⊔ fut W S a']
        fun ω => H ω * Q ω * Real.cos (φ + lin W c ω) :=
      (((hH.mono le_sup_left le_rfl).mul (hQ.mono le_sup_right le_rfl)).mono
        (past_sup_fut_mono _ h2) le_rfl).mul ((mcos.mono (past_mono h1) le_rfl).mono
          le_sup_left le_rfl)
    have m2 : Measurable[fut W Sᶜ a'] fun ω => W i b' ω - W i a' ω :=
      measurable_fut hi le_rfl h3
    have := integral_mul_of_indep (h.indep_fut S a') (sup_le (h.past_le _) (h.fut_le _ _))
      (h.fut_le _ _) m1 m2
    rw [h.integral_inc, mul_zero] at this
    rw [← this]
    exact integral_congr_ae (Eventually.of_forall fun ω => by simp only; ring)
  rcases le_total b s with h1 | h1
  · exact before a b le_rfl hab h1
  rcases le_total s a with h2 | h2
  · exact after a b le_rfl h2 hab
  have e : ∀ ω, H ω * Q ω * (Real.cos (φ + lin W c ω) * (W i b ω - W i a ω)) =
      H ω * Q ω * (Real.cos (φ + lin W c ω) * (W i s ω - W i a ω)) +
      H ω * Q ω * (Real.cos (φ + lin W c ω) * (W i b ω - W i s ω)) := fun ω => by ring
  simp only [e]
  rw [integral_add (integrable_mul' hX2 (h.memLp_trig c φ i a s))
    (integrable_mul' hX2 (h.memLp_trig c φ i s b)), before a s le_rfl h2 le_rfl,
    after s b h2 le_rfl h1, add_zero]

/-- A bounded function of the past times a centred square-integrable function of the later
increments of the coordinates in `S`, decided by time one, is an integral against them. -/
theorem isInt_past_mul_fut (h : IsBrownianFamily W P) {S : Set ι} {s : ℝ≥0} (hs : s ≤ 1)
    {H Q : Ω → ℝ} (hH : Measurable[past W s] H) {C : ℝ} (hC : ∀ ω, |H ω| ≤ C)
    (hQ : Measurable[fut W S s] Q) (hQ1 : Measurable[past W 1] Q) (hQ2 : MemLp Q 2 P)
    (h0 : ∫ ω, Q ω ∂P = 0) : IsInt P W S fun ω => H ω * Q ω := by
  have : IsProbabilityMeasure P := h.independent.isProbabilityMeasure
  have hHm := (hH.mono (h.past_le s) le_rfl).aestronglyMeasurable (μ := P)
  refine h.isInt_of_orth S (memLp_bdd_mul hHm hC hQ2) ((hH.mono (past_mono hs) le_rfl).mul
    hQ1).stronglyMeasurable.aestronglyMeasurable ?_ fun i hi =>
      trigOrth_past_mul_fut h hH hC hQ hQ2 h0 hi
  have := integral_mul_of_indep (h.indep_past_fut s) (h.past_le s) (h.fut_le _ _) hH (hQ.mono (by
    refine iSup_le fun p => ?_
    exact le_iSup (fun p : (↥(Set.univ : Set ι)) × Set.Ici s => MeasurableSpace.comap
      (fun ω => W p.1 p.2 ω - W p.1 s ω) inferInstance) (⟨p.1.1, trivial⟩, p.2)) le_rfl)
  rw [this, h0, mul_zero]

end General

variable {D : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {B A : Fin D → ℝ≥0 → Ω → ℝ}
  {α : ℝ}

theorem measurable_futA_dC (q : Fin D → ℝ) {s : ℝ≥0} (hs : s ≤ 1) :
    Measurable[fut (Sum.elim B A) (Set.range Sum.inr) s] (lin (Sum.elim B A) (dC 0 q s)) := by
  have e : lin (Sum.elim B A) (dC 0 q s) = fun ω =>
      ∑ i, q i * ((Sum.elim B A) (Sum.inr i) 1 ω - (Sum.elim B A) (Sum.inr i) s ω) :=
    funext fun ω => by rw [lin_dC]; simp
  rw [e]
  exact Finset.measurable_fun_sum _ fun i _ =>
    (measurable_fut (Set.mem_range_self i) le_rfl hs).const_mul _

variable (h : IsBrownianFamily (Sum.elim B A) P)
include h

/-- Under a payoff, the later increments of `A` keep their law and stay independent of the past. -/
theorem payoff_mul_futA {F : Ω → ℝ} (hF : IsBrownianPayoff P B A α F) {s : ℝ≥0} (hs : s ≤ 1)
    {H Q : Ω → ℝ} (hH : Measurable[past (Sum.elim B A) s] H) {C : ℝ} (hC : ∀ ω, |H ω| ≤ C)
    (hQ : Measurable[fut (Sum.elim B A) (Set.range Sum.inr) s] Q)
    (hQ1 : Measurable[past (Sum.elim B A) 1] Q) (hQ2 : MemLp Q 2 P) :
    ∫ ω, F ω * (H ω * Q ω) ∂P = (∫ ω, F ω * H ω ∂P) * ∫ ω, Q ω ∂P := by
  have : IsProbabilityMeasure P := h.independent.isProbabilityMeasure
  set q := ∫ ω, Q ω ∂P with hq
  have h1 := isInt_past_mul_fut h hs hH hC (hQ.sub_const q) (hQ1.sub_const q)
    (hQ2.sub (memLp_const q)) (by
      rw [integral_sub (hQ2.integrable (by norm_num)) (integrable_const _)]; simp [hq])
  have h2 := hF.integral_mul_A h h1
  have hF2 : MemLp F 2 P := hF.memLp h
  have hHm := (hH.mono (h.past_le s) le_rfl).aestronglyMeasurable (μ := P)
  have i1 := integrable_mul' hF2 (memLp_bdd_mul hHm hC hQ2)
  have i2 := (integrable_mul' hF2 (memLp_of_abs_le hHm hC)).mul_const q
  have e : (fun ω => F ω * (H ω * (Q ω - q))) = fun ω => F ω * (H ω * Q ω) - F ω * H ω * q := by
    ext ω; ring
  rw [e, integral_sub i1 i2, integral_mul_const] at h2
  linarith

/-- The constant payoff. -/
theorem payoff_const (hα : 0 ≤ α ∧ α ≤ 1) : IsBrownianPayoff P B A α fun _ => α := by
  refine ⟨Eventually.of_forall fun _ => hα, ?_⟩
  have : (fun _ : Ω => α - α) = fun _ => 0 := by ext; simp
  rw [this]; exact isIto_iff_B.2 IsInt.zero

end MartingalePowerUnknownTickSizesSynthesis
