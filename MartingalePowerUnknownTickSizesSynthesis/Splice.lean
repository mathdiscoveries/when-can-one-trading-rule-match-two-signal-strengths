/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module


public import MartingalePowerUnknownTickSizesSynthesis.Loss

/-!
# Changing a payoff after a fixed time

Let `s ≤ 1`. On an event of the past up to time `s`, a payoff may be replaced by any variable with
values in `[0, 1]` that is decided by time one, by the past up to `s` and the later increments of
`B`, and has the same conditional mean given that past on the event.
-/

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace MartingalePowerUnknownTickSizesSynthesis

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}

/-- Fubini for two independent σ-algebras. -/
theorem integral_indep_prod {Ω : Type*} {m₁ m₂ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (hi : Indep m₁ m₂ P) (h₁ : m₁ ≤ mΩ) (h₂ : m₂ ≤ mΩ) {E E' : Type*} [MeasurableSpace E]
    [MeasurableSpace E'] {X : Ω → E} {Y : Ω → E'} (hX : Measurable[m₁] X) (hY : Measurable[m₂] Y)
    {Ψ : E × E' → ℝ} (hΨ : Measurable Ψ) (hint : Integrable (fun ω => Ψ (X ω, Y ω)) P) :
    ∫ ω, Ψ (X ω, Y ω) ∂P = ∫ ω, ∫ y, Ψ (X ω, y) ∂(P.map Y) ∂P := by
  have mX := hX.mono h₁ le_rfl
  have mY := hY.mono h₂ le_rfl
  have h3 : IndepFun X Y P :=
    indep_of_indep_of_le_left (indep_of_indep_of_le_right hi hY.comap_le) hX.comap_le
  have h4 := (indepFun_iff_map_prod_eq_prod_map_map mX.aemeasurable mY.aemeasurable).1 h3
  have : IsProbabilityMeasure (P.map Y) :=
    (Measure.isProbabilityMeasure_map_iff mY.aemeasurable).2 inferInstance
  have : IsProbabilityMeasure (P.map X) :=
    (Measure.isProbabilityMeasure_map_iff mX.aemeasurable).2 inferInstance
  have h5 : Integrable Ψ ((P.map X).prod (P.map Y)) := by
    rw [← h4, integrable_map_measure hΨ.aestronglyMeasurable (mX.prodMk mY).aemeasurable]
    exact hint
  have h6 : ∫ ω, Ψ (X ω, Y ω) ∂P = ∫ p, Ψ p ∂((P.map X).prod (P.map Y)) := by
    rw [← h4, integral_map (mX.prodMk mY).aemeasurable hΨ.aestronglyMeasurable]
  rw [h6, integral_prod _ h5, integral_map mX.aemeasurable]
  exact h5.aestronglyMeasurable.integral_prod_right'

variable {D : ℕ} {B A : Fin D → ℝ≥0 → Ω → ℝ} {α : ℝ}

theorem past_sup_fut_mono {ι : Type*} {W : ι → ℝ≥0 → Ω → ℝ} (S : Set ι) {s a : ℝ≥0} (hsa : s ≤ a) :
    past W s ⊔ fut W S s ≤ past W a ⊔ fut W S a := by
  refine sup_le ((past_mono hsa).trans le_sup_left) (iSup_le fun p => ?_)
  obtain ⟨⟨i, hi⟩, ⟨r, hr⟩⟩ := p
  have hr' : s ≤ r := hr
  refine Measurable.comap_le (m₁ := past W a ⊔ fut W S a) ?_
  show Measurable[past W a ⊔ fut W S a] fun ω => W i r ω - W i s ω
  have m1 : ∀ t, t ≤ a → Measurable[past W a ⊔ fut W S a] (W i t) := fun t ht =>
    (measurable_past i ht).mono le_sup_left le_rfl
  rcases le_total r a with h | h
  · exact (m1 r h).sub (m1 s hsa)
  · have m2 : Measurable[past W a ⊔ fut W S a] fun ω => W i r ω - W i a ω :=
      (measurable_fut hi le_rfl h).mono le_sup_right le_rfl
    have e : (fun ω => W i r ω - W i s ω) = fun ω => (W i r ω - W i a ω) + (W i a ω - W i s ω) := by
      ext ω; ring
    rw [e]
    exact m2.add ((m1 a le_rfl).sub (m1 s hsa))

theorem IsBrownianPayoff.orth (h : IsBrownianFamily (Sum.elim B A) P) {F : Ω → ℝ}
    (hF : IsBrownianPayoff P B A α F) (i : Fin D) {a b : ℝ≥0} (hab : a ≤ b)
    {G : Ω → ℝ} (hG : Measurable[past (Sum.elim B A) a] G) {C : ℝ} (hC : ∀ ω, |G ω| ≤ C) :
    ∫ ω, F ω * (G ω * (A i b ω - A i a ω)) ∂P = 0 := by
  have : IsProbabilityMeasure P := h.independent.isProbabilityMeasure
  have h1 := (isIto_iff_B.1 hF.2).orth h (i := Sum.inr i) (by simp) hab hG hC
  have h2 : ∫ ω, α * (G ω * ((Sum.elim B A) (Sum.inr i) b ω - (Sum.elim B A) (Sum.inr i) a ω)) ∂P
      = 0 := by rw [integral_const_mul, h.integral_past_mul_inc hab hG, mul_zero]
  have hL : MemLp (fun ω => G ω * ((Sum.elim B A) (Sum.inr i) b ω -
      (Sum.elim B A) (Sum.inr i) a ω)) 2 P := (h.memLp_past_mul_inc hab hG
    (memLp_of_abs_le (hG.mono (h.past_le _) le_rfl).aestronglyMeasurable hC)).1
  have h3 := integrable_mul' (hF.memLp h) hL
  have h4 : Integrable (fun ω => α * (G ω * ((Sum.elim B A) (Sum.inr i) b ω -
      (Sum.elim B A) (Sum.inr i) a ω))) P := (hL.integrable (by norm_num)).const_mul α
  simp_rw [sub_mul] at h1
  rw [integral_sub h3 h4, h2, sub_zero] at h1
  exact h1

/-- Replacing a payoff on an event of the past. -/
theorem splice (h : IsBrownianFamily (Sum.elim B A) P) {F Y : Ω → ℝ}
    (hF : IsBrownianPayoff P B A α F) {s : ℝ≥0} (hs : s ≤ 1) {E : Set Ω}
    (hE : MeasurableSet[past (Sum.elim B A) s] E) (hY01 : ∀ ω, 0 ≤ Y ω ∧ Y ω ≤ 1)
    (hY1 : Measurable[past (Sum.elim B A) 1] Y)
    (hYs : Measurable[past (Sum.elim B A) s ⊔ fut (Sum.elim B A) (Set.range Sum.inl) s] Y)
    (hmean : ∀ H : Ω → ℝ, Measurable[past (Sum.elim B A) s] H → MemLp H 2 P →
      ∫ ω, E.indicator 1 ω * H ω * Y ω ∂P = ∫ ω, E.indicator 1 ω * H ω * F ω ∂P) :
    IsBrownianPayoff P B A α fun ω => F ω + E.indicator 1 ω * (Y ω - F ω) := by
  have : IsProbabilityMeasure P := h.independent.isProbabilityMeasure
  obtain ⟨h01, hm, hc, ho⟩ := (payoff_iff h).1 hF
  have hF2 : MemLp F 2 P := hF.memLp h
  have hY2 : MemLp Y 2 P := memLp_of_unit (hY1.mono (h.past_le 1) le_rfl).aestronglyMeasurable
    (Eventually.of_forall hY01)
  have mE : Measurable[past (Sum.elim B A) s] (E.indicator (1 : Ω → ℝ)) :=
    Measurable.indicator (m := past (Sum.elim B A) s)
      (@measurable_const _ _ _ (past (Sum.elim B A) s) 1) hE
  have bE : ∀ ω, |E.indicator (1 : Ω → ℝ) ω| ≤ 1 := fun ω => by
    by_cases hω : ω ∈ E <;> simp [hω]
  have mE' : AEStronglyMeasurable (E.indicator (1 : Ω → ℝ)) P :=
    (mE.mono (h.past_le s) le_rfl).aestronglyMeasurable
  have hEH : ∀ {H : Ω → ℝ}, MemLp H 2 P → MemLp (fun ω => E.indicator (1 : Ω → ℝ) ω * H ω) 2 P :=
    fun hH => memLp_bdd_mul mE' bE hH
  -- it is enough that the change is orthogonal to a test function
  have key : ∀ T : Ω → ℝ, MemLp T 2 P →
      ∫ ω, E.indicator 1 ω * T ω * Y ω ∂P = ∫ ω, E.indicator 1 ω * T ω * F ω ∂P →
      ∫ ω, (F ω + E.indicator 1 ω * (Y ω - F ω)) * T ω ∂P = ∫ ω, F ω * T ω ∂P := by
    intro T hT hTe
    have i1 := integrable_mul' hF2 hT
    have i2 := integrable_mul' (hEH hT) hY2
    have i3 := integrable_mul' (hEH hT) hF2
    have i4 : Integrable (fun ω => E.indicator (1 : Ω → ℝ) ω * T ω * Y ω -
      E.indicator (1 : Ω → ℝ) ω * T ω * F ω) P := i2.sub i3
    have e : (fun ω => (F ω + E.indicator (1 : Ω → ℝ) ω * (Y ω - F ω)) * T ω) =
        fun ω => F ω * T ω + (E.indicator (1 : Ω → ℝ) ω * T ω * Y ω -
          E.indicator (1 : Ω → ℝ) ω * T ω * F ω) := by ext ω; ring
    rw [e, integral_add i1 i4, integral_sub i2 i3, hTe, sub_self, add_zero]
  rw [payoff_iff h]
  refine ⟨?_, ?_, ?_, fun i => ?_⟩
  · filter_upwards [h01] with ω hω
    by_cases hE' : ω ∈ E
    · simp only [Set.indicator_of_mem hE', Pi.one_apply, one_mul, add_sub_cancel]; exact hY01 ω
    · simp only [Set.indicator_of_notMem hE', zero_mul, add_zero]; exact hω
  · exact hm.add ((mE.mono (past_mono hs) le_rfl).stronglyMeasurable.aestronglyMeasurable.mul
      (hY1.stronglyMeasurable.aestronglyMeasurable.sub hm))
  · have h1 := key (fun _ => 1) (memLp_const 1) (hmean _ measurable_const (memLp_const 1))
    simp only [mul_one] at h1
    rw [h1, hc]
  · intro c φ a b hab hb hc'
    have mcos : Measurable[past (Sum.elim B A) a] fun ω => Real.cos (φ + lin (Sum.elim B A) c ω) :=
      measurable_past_cos φ hc'
    have bcos : ∀ ω, |Real.cos (φ + lin (Sum.elim B A) c ω)| ≤ 1 := fun _ => Real.abs_cos_le_one _
    -- increments before the time `s`
    have before : ∀ a' b' : ℝ≥0, a ≤ a' → a' ≤ b' → b' ≤ s →
        ∫ ω, (F ω + E.indicator 1 ω * (Y ω - F ω)) *
          (Real.cos (φ + lin (Sum.elim B A) c ω) * (A i b' ω - A i a' ω)) ∂P = 0 := by
      intro a' b' h1 h2 h3
      have mc := mcos.mono (past_mono h1) le_rfl
      have mH : Measurable[past (Sum.elim B A) s] fun ω =>
          Real.cos (φ + lin (Sum.elim B A) c ω) * (A i b' ω - A i a' ω) :=
        (mcos.mono (past_mono (h1.trans (h2.trans h3))) le_rfl).mul
          ((measurable_past (W := Sum.elim B A) (Sum.inr i) h3).sub
            (measurable_past (W := Sum.elim B A) (Sum.inr i) (h2.trans h3)))
      have hT : MemLp (fun ω => Real.cos (φ + lin (Sum.elim B A) c ω) *
        (A i b' ω - A i a' ω)) 2 P := h.memLp_trig c φ (Sum.inr i) a' b'
      rw [key _ hT (hmean _ mH hT)]
      exact hF.orth h i h2 mc bcos
    -- increments after the time `s`
    have after : ∀ a' b' : ℝ≥0, a ≤ a' → s ≤ a' → a' ≤ b' →
        ∫ ω, (F ω + E.indicator 1 ω * (Y ω - F ω)) *
          (Real.cos (φ + lin (Sum.elim B A) c ω) * (A i b' ω - A i a' ω)) ∂P = 0 := by
      intro a' b' h1 h2 h3
      have mc := mcos.mono (past_mono h1) le_rfl
      have mE2 := mE.mono (past_mono h2) le_rfl
      have hT : MemLp (fun ω => Real.cos (φ + lin (Sum.elim B A) c ω) *
        (A i b' ω - A i a' ω)) 2 P := h.memLp_trig c φ (Sum.inr i) a' b'
      have e1 : ∫ ω, E.indicator 1 ω *
          (Real.cos (φ + lin (Sum.elim B A) c ω) * (A i b' ω - A i a' ω)) * F ω ∂P = 0 := by
        have := hF.orth h i h3 (mE2.mul mc) (C := 1) fun ω => by
          rw [Pi.mul_apply, abs_mul]; exact (mul_le_mul (bE ω) (bcos ω) (abs_nonneg _) zero_le_one).trans (mul_one _).le
        rw [← this]
        refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
        simp only [Pi.mul_apply]; ring
      have e2 : ∫ ω, E.indicator 1 ω *
          (Real.cos (φ + lin (Sum.elim B A) c ω) * (A i b' ω - A i a' ω)) * Y ω ∂P = 0 := by
        have hi := h.indep_fut (Set.range Sum.inl) a'
        have m1 : Measurable[past (Sum.elim B A) a' ⊔ fut (Sum.elim B A) (Set.range Sum.inl) a']
            fun ω => E.indicator 1 ω * Real.cos (φ + lin (Sum.elim B A) c ω) * Y ω :=
          ((mE2.mul mc).mono le_sup_left le_rfl).mul (hYs.mono (past_sup_fut_mono _ h2) le_rfl)
        have m2 : Measurable[fut (Sum.elim B A) (Set.range Sum.inl)ᶜ a']
            fun ω => (Sum.elim B A) (Sum.inr i) b' ω - (Sum.elim B A) (Sum.inr i) a' ω :=
          measurable_fut (by simp) le_rfl h3
        have := integral_mul_of_indep hi (sup_le (h.past_le _) (h.fut_le _ _)) (h.fut_le _ _) m1 m2
        rw [h.integral_inc, mul_zero] at this
        rw [← this]
        refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
        simp only [Sum.elim_inr]; ring
      rw [key _ hT (e2.trans e1.symm)]
      exact hF.orth h i h3 mc bcos
    rcases le_total b s with h1 | h1
    · exact before a b le_rfl hab h1
    rcases le_total s a with h2 | h2
    · exact after a b le_rfl h2 hab
    have e : ∀ ω, (F ω + E.indicator (1 : Ω → ℝ) ω * (Y ω - F ω)) *
        (Real.cos (φ + lin (Sum.elim B A) c ω) *
          ((Sum.elim B A) (Sum.inr i) b ω - (Sum.elim B A) (Sum.inr i) a ω)) =
        (F ω + E.indicator 1 ω * (Y ω - F ω)) *
          (Real.cos (φ + lin (Sum.elim B A) c ω) * (A i s ω - A i a ω)) +
        (F ω + E.indicator 1 ω * (Y ω - F ω)) *
          (Real.cos (φ + lin (Sum.elim B A) c ω) * (A i b ω - A i s ω)) := fun ω => by
      simp only [Sum.elim_inr]; ring
    have hN : MemLp (fun ω => F ω + E.indicator (1 : Ω → ℝ) ω * (Y ω - F ω)) 2 P :=
      hF2.add (hEH (hY2.sub hF2))
    have hT : ∀ a' b' : ℝ≥0, MemLp (fun ω => Real.cos (φ + lin (Sum.elim B A) c ω) *
        (A i b' ω - A i a' ω)) 2 P := fun a' b' => h.memLp_trig c φ (Sum.inr i) a' b'
    simp only [e]
    rw [integral_add (integrable_mul' hN (hT a s)) (integrable_mul' hN (hT s b)), before a s le_rfl h2 le_rfl,
      after s b h2 le_rfl h1, add_zero]

end MartingalePowerUnknownTickSizesSynthesis
