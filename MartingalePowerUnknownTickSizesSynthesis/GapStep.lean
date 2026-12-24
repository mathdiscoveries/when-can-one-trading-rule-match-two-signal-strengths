/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module


public import MartingalePowerUnknownTickSizesSynthesis.GapPoint

/-!
# The gain of a payoff with a small conditional mean, from above
-/

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace MartingalePowerUnknownTickSizesSynthesis

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

/-- If `x ≤ 1` and `0 ≤ y ≤ 1`, then `x * y ≤ 1`. -/
theorem mul_le_one_aux {x y : ℝ} (hx : x ≤ 1) (hy : 0 ≤ y) (hy1 : y ≤ 1) : x * y ≤ 1 :=
  (mul_le_of_le_one_left hy hx).trans hy1

variable {D : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {B A : Fin D → ℝ≥0 → Ω → ℝ}
  {α : ℝ} (h : IsBrownianFamily (Sum.elim B A) P)
include h

theorem measurable_zB (ρ : ℝ) (s : ℝ≥0) : Measurable (zB B A ρ s) := by
  refine Measurable.of_eval fun i => ?_
  unfold zB
  exact ((measurable_pi_apply i).comp (measurable_evid h ρ s)).add
    (((h.measurable (Sum.inl i) 1).sub (h.measurable (Sum.inl i) s)).const_mul ρ)

theorem xA_facts {ρ : ℝ} (hρ : ρ ^ 2 ≤ 1) {s : ℝ≥0} (hs : s ≤ 1) (v : Fin D → ℝ) :
    MemLp (fun ω => xA B A ρ s v ω ^ 2) 2 P ∧
    Measurable[fut (Sum.elim B A) (Set.range Sum.inr) s] (fun ω => xA B A ρ s v ω ^ 2) ∧
    Measurable[past (Sum.elim B A) 1] (fun ω => xA B A ρ s v ω ^ 2) ∧
    ∫ ω, xA B A ρ s v ω ^ 2 ∂P ≤
      2 * (∑ i, v i ^ 2) * Real.exp (2 * ∑ i, v i ^ 2) * (1 - (s : ℝ)) := by
  have : IsProbabilityMeasure P := h.independent.isProbabilityMeasure
  set c := dC (D := D) 0 (fun i => √(1 - ρ ^ 2) * v i) s with hc
  refine ⟨?_, ?_, ?_, ?_⟩
  · have e1 : (fun ω => xA B A ρ s v ω ^ 2) = fun ω =>
        (Real.exp (lin (Sum.elim B A) (c ++ c) ω) - 2 * Real.exp (lin (Sum.elim B A) c ω)) + 1 := by
      funext ω; rw [xA, lin_append, Real.exp_add]; ring
    rw [e1]
    exact ((h.memLp_exp (c ++ c) ENNReal.ofNat_ne_top).sub
      ((h.memLp_exp c ENNReal.ofNat_ne_top).const_mul 2)).add (memLp_const 1)
  · exact ((Real.measurable_exp.comp (measurable_futA_dC _ hs)).sub_const 1).pow_const 2
  · exact ((Real.measurable_exp.comp (measurable_past_dC _ _ hs)).sub_const 1).pow_const 2
  · have h1 := integral_exp_sub_one_sq h c
    have h2 : covC c c = (1 - ρ ^ 2) * (∑ i, v i ^ 2) * (1 - (s : ℝ)) := by
      rw [hc, covC_dC _ _ _ _ hs, Finset.mul_sum]
      congr 1
      simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_add]
      refine Finset.sum_congr rfl fun i _ => ?_
      have := Real.mul_self_sqrt (show (0 : ℝ) ≤ 1 - ρ ^ 2 by linarith)
      calc _ = (√(1 - ρ ^ 2) * √(1 - ρ ^ 2)) * v i ^ 2 := by ring
        _ = _ := by rw [this]
    have hV : 0 ≤ ∑ i, v i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    have hr0 := one_sub_nonneg hs
    have hr1 := one_sub_le_one s
    have h3 : covC c c ≤ (∑ i, v i ^ 2) * (1 - (s : ℝ)) := by
      rw [h2]
      refine mul_le_mul_of_nonneg_right ?_ hr0
      exact mul_le_of_le_one_left hV (by nlinarith [sq_nonneg ρ])
    have h4 : covC c c ≤ ∑ i, v i ^ 2 := h3.trans (mul_le_of_le_one_right hV hr1)
    have h0 := h.covC_self_nonneg c
    calc _ ≤ 2 * covC c c * Real.exp (2 * covC c c) := h1
      _ ≤ 2 * ((∑ i, v i ^ 2) * (1 - (s : ℝ))) * Real.exp (2 * ∑ i, v i ^ 2) := by gcongr
      _ = _ := by ring

theorem gain_upper_one {a ρ M δ R₁ : ℝ} (ha : 0 ≤ a) (hρ : 0 < ρ ∧ ρ < 1) (hδ : 0 < δ)
    (hδ1 : δ < 1) : ∃ K : ℝ, 0 ≤ K ∧ ∀ s : ℝ≥0, s < 1 →
      ∀ E, MeasurableSet[past (Sum.elim B A) s] E → (∀ ω ∈ E, ∀ i, |evid B A ρ s ω i| ≤ M) →
      ∀ Y, 0 ≤ Y → √(1 - (s : ℝ)) * ((1 + δ) / (1 - δ) * Y) ≤ R₁ →
      ∀ F, IsBrownianPayoff P B A α F →
      P.real E * Real.exp (-Y ^ 2 / 2) ≤ ∫ ω, E.indicator 1 ω * F ω ∂P →
      Integrable (fun ω => E.indicator 1 ω * F ω *
        ((far B s (√(1 - (s : ℝ)) * ((1 + δ) / (1 - δ) * Y)))ᶜ.indicator 1 ω *
          (ch a (zB B A ρ s ω) - ch a (evid B A ρ s ω)))) P ∧
      ∫ ω, E.indicator 1 ω * F ω * (ch a (evid B A ρ 1 ω) - ch a (evid B A ρ s ω)) ∂P ≤
        ∫ ω, E.indicator 1 ω * F ω *
          ((far B s (√(1 - (s : ℝ)) * ((1 + δ) / (1 - δ) * Y)))ᶜ.indicator 1 ω *
            (ch a (zB B A ρ s ω) - ch a (evid B A ρ s ω))) ∂P +
          √(1 - (s : ℝ)) * (K * ∫ ω, E.indicator 1 ω * F ω ∂P) := by
  have : IsProbabilityMeasure P := h.independent.isProbabilityMeasure
  have hρ' : |ρ| ≤ 1 := by rw [abs_of_pos hρ.1]; exact hρ.2.le
  have hρ2 : ρ ^ 2 ≤ 1 := by nlinarith [hρ.1, hρ.2]
  obtain ⟨Kf, hKf, hfar⟩ := far_moment h hδ hδ1 (M := 2 * a + 1) (by linarith)
  set k₁ := Real.exp (2 * (a * (D * M))) * Real.exp (2 * a * (D * R₁)) with hk₁
  set k₂ := Real.exp (a * (D * M)) * a + Real.exp (2 * (a * (D * M))) with hk₂
  set k₃ := 2 * (D * a ^ 2) * Real.exp (2 * (D * a ^ 2)) with hk₃
  have hk2 : 0 ≤ k₂ := by positivity
  refine ⟨k₁ + k₂ * Kf + k₃, by positivity, fun s hs E hE hM Y hY hR F hF hP => ?_⟩
  set R := √(1 - (s : ℝ)) * ((1 + δ) / (1 - δ) * Y) with hRdef
  have hsr : 0 < √(1 - (s : ℝ)) := Real.sqrt_pos.2 (one_sub_pos hs)
  set q := √(1 - (s : ℝ)) with hq
  set c := ∫ ω, E.indicator 1 ω * F ω ∂P with hc
  have hF2 : MemLp F 2 P := hF.memLp h
  have j1 := memLp_ind_mul h hE hF2
  have hunit := ind_mul_unit (P := P) E hF.1
  have c2 : ∀ t : ℝ≥0, MemLp (fun ω => ch a (evid B A ρ t ω)) 2 P := fun t =>
    memLp_ch_evid h ρ t a ENNReal.ofNat_ne_top
  have mch : Measurable (ch a : (Fin D → ℝ) → ℝ) :=
    (continuous_ch.comp (Continuous.prodMk_right a)).measurable
  have mfar := measurableSet_far h s R
  have mE : MeasurableSet E := h.past_le s _ hE
  -- integrability of the four parts
  have hC0 : 0 ≤ c := integral_nonneg_of_ae (hunit.mono fun ω hω => hω.1)
  have i1 : Integrable (fun ω => E.indicator 1 ω * F ω * ((far B s R)ᶜ.indicator 1 ω *
      (ch a (zB B A ρ s ω) - ch a (evid B A ρ s ω)))) P := by
    refine Integrable.of_bound (C := Real.exp (a * (D * M)) * (a * (D * R₁) *
      Real.exp (a * (D * R₁)))) ?_ ?_
    · exact j1.aestronglyMeasurable.mul ((measurable_const.indicator mfar.compl).mul
        ((mch.comp (measurable_zB h ρ s)).sub (mch.comp (measurable_evid h ρ s)))).aestronglyMeasurable
    · filter_upwards [hunit] with ω hω
      by_cases hωE : ω ∈ E
      · by_cases hωf : ω ∈ far B s R
        · rw [Set.indicator_of_notMem (s := (far B s R)ᶜ) (by simpa using hωf)]
          have hR0 : 0 ≤ R := by have : 0 < 1 - δ := by linarith
                                 positivity
          have : 0 ≤ R₁ := hR0.trans hR
          simp only [zero_mul, mul_zero, norm_zero]; positivity
        · rw [Set.indicator_of_mem (s := (far B s R)ᶜ) (by simpa using hωf), Real.norm_eq_abs,
            abs_mul, Pi.one_apply, one_mul, abs_of_nonneg hω.1]
          have h1 := ch_zB_sub_le (B := B) ha hρ' s (hM ω hωE)
          have hn : ∑ i, |B i 1 ω - B i s ω| ≤ D * R₁ := (l1_le_nB s ω).trans
            (mul_le_mul_of_nonneg_left ((not_lt.1 hωf).trans hR) (Nat.cast_nonneg D))
          have hn0 : 0 ≤ ∑ i, |B i 1 ω - B i s ω| := Finset.sum_nonneg fun i _ => abs_nonneg _
          have hn1 : 0 ≤ D * R₁ := hn0.trans hn
          have h2 : |ch a (zB B A ρ s ω) - ch a (evid B A ρ s ω)| ≤ Real.exp (a * (D * M)) *
              (a * (D * R₁) * Real.exp (a * (D * R₁))) := h1.trans (by gcongr)
          exact (mul_le_of_le_one_left (abs_nonneg _) hω.2).trans h2
      · have hR0 : 0 ≤ R := by have : 0 < 1 - δ := by linarith
                               positivity
        have : 0 ≤ R₁ := hR0.trans hR
        rw [Set.indicator_of_notMem hωE]
        simp only [zero_mul, norm_zero]; positivity
  refine ⟨i1, ?_⟩
  have i2 : Integrable (fun ω => E.indicator 1 ω * F ω) P := j1.integrable (by norm_num)
  have i3 : Integrable (fun ω => E.indicator 1 ω * ((far B s R).indicator 1 ω *
      Real.exp ((2 * a + 1) * b1 B s ω))) P := by
    refine ((memLp_exp_b1 h (2 * a + 1) s (p := 1) ENNReal.one_ne_top).integrable le_rfl).mono'
      ((measurable_const.indicator mE).mul ((measurable_const.indicator mfar).mul
        (Real.measurable_exp.comp ((measurable_b1 h s).const_mul _)))).aestronglyMeasurable
      (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (ind_unit h E ω).1,
      abs_of_nonneg (ind_unit h (far B s R) ω).1, abs_of_pos (Real.exp_pos _), ← mul_assoc]
    exact mul_le_of_le_one_left (Real.exp_pos _).le (mul_le_one_aux (ind_unit h E ω).2
      (ind_unit h (far B s R) ω).1 (ind_unit h (far B s R) ω).2)
  have i4 : ∀ ε : Fin D → Bool, Integrable (fun ω => E.indicator 1 ω * F ω *
      xA B A ρ s (fun i => a * sg ε i) ω ^ 2) P := fun ε =>
    integrable_mul' j1 (xA_facts h hρ2 hs.le _).1
  have i5 : Integrable (fun ω => ∑ ε : Fin D → Bool, E.indicator 1 ω * F ω *
      xA B A ρ s (fun i => a * sg ε i) ω ^ 2) P := integrable_finsetSum _ fun ε _ => i4 ε
  -- the pointwise bound
  have hpt : ∀ᵐ ω ∂P, E.indicator 1 ω * F ω * (ch a (evid B A ρ 1 ω) - ch a (evid B A ρ s ω)) ≤
      E.indicator 1 ω * F ω * ((far B s R)ᶜ.indicator 1 ω *
        (ch a (zB B A ρ s ω) - ch a (evid B A ρ s ω))) +
      (q * k₁ * (E.indicator 1 ω * F ω) +
      (q * k₂ * (E.indicator 1 ω * ((far B s R).indicator 1 ω *
        Real.exp ((2 * a + 1) * b1 B s ω))) +
      (1 / q * (1 / 2) ^ D) * ∑ ε : Fin D → Bool, E.indicator 1 ω * F ω *
        xA B A ρ s (fun i => a * sg ε i) ω ^ 2)) := by
    filter_upwards [hunit] with ω hω
    by_cases hωE : ω ∈ E
    · have h1 := gain_pointwise ha hρ' hs hR (hM ω hωE) hω.1 hω.2
      rw [Set.indicator_of_mem hωE] at h1 ⊢
      simp only [Pi.one_apply, one_mul] at h1 ⊢
      refine h1.trans (le_of_eq ?_)
      simp only [hk₁, hk₂]; ring
    · rw [Set.indicator_of_notMem hωE]
      simp
  have iL : Integrable (fun ω => E.indicator 1 ω * F ω *
      (ch a (evid B A ρ 1 ω) - ch a (evid B A ρ s ω))) P := integrable_mul' j1 ((c2 1).sub (c2 s))
  have t2 := i2.const_mul (q * k₁)
  have t3 := i3.const_mul (q * k₂)
  have t4 := i5.const_mul (1 / q * (1 / 2) ^ D)
  have t34 : Integrable (fun ω => q * k₂ * (E.indicator 1 ω * ((far B s R).indicator 1 ω *
        Real.exp ((2 * a + 1) * b1 B s ω))) +
      (1 / q * (1 / 2) ^ D) * ∑ ε : Fin D → Bool, E.indicator 1 ω * F ω *
        xA B A ρ s (fun i => a * sg ε i) ω ^ 2) P := t3.add t4
  have t234 : Integrable (fun ω => q * k₁ * (E.indicator 1 ω * F ω) +
      (q * k₂ * (E.indicator 1 ω * ((far B s R).indicator 1 ω *
        Real.exp ((2 * a + 1) * b1 B s ω))) +
      (1 / q * (1 / 2) ^ D) * ∑ ε : Fin D → Bool, E.indicator 1 ω * F ω *
        xA B A ρ s (fun i => a * sg ε i) ω ^ 2)) P := t2.add t34
  refine (integral_mono_ae iL (i1.add t234) hpt).trans ?_
  have e1 := integral_add i1 t234
  have e2 := integral_add t2 t34
  have e3 := integral_add t3 t4
  refine (le_of_eq e1).trans ?_
  rw [e2, e3, integral_const_mul, integral_const_mul, integral_const_mul]
  have hx : ∀ ε ∈ (Finset.univ : Finset (Fin D → Bool)), ∫ ω, E.indicator 1 ω * F ω *
      xA B A ρ s (fun i => a * sg ε i) ω ^ 2 ∂P ≤ c * (k₃ * q ^ 2) := fun ε _ => by
    obtain ⟨x1, x2, x3, x4⟩ := xA_facts h hρ2 hs.le fun i => a * sg ε i
    have h1 := payoff_mul_futA h hF hs.le (measurable_ind h hE) (C := 1)
      (fun ω => by rw [abs_of_nonneg (ind_unit h E ω).1]; exact (ind_unit h E ω).2) x2 x3 x1
    rw [sum_sg_sq] at x4
    rw [hq, Real.sq_sqrt (one_sub_nonneg hs.le)]
    calc _ = ∫ ω, F ω * (E.indicator 1 ω * xA B A ρ s (fun i => a * sg ε i) ω ^ 2) ∂P :=
          integral_congr_ae (Eventually.of_forall fun ω => by simp only; ring)
      _ = c * ∫ ω, xA B A ρ s (fun i => a * sg ε i) ω ^ 2 ∂P := by
          rw [h1]; congr 1
          exact integral_congr_ae (Eventually.of_forall fun ω => mul_comm _ _)
      _ ≤ _ := mul_le_mul_of_nonneg_left x4 hC0
  have hx' : ∫ ω, ∑ ε : Fin D → Bool, E.indicator 1 ω * F ω *
      xA B A ρ s (fun i => a * sg ε i) ω ^ 2 ∂P ≤
      ((Finset.univ : Finset (Fin D → Bool)).card : ℝ) * (c * (k₃ * q ^ 2)) := by
    rw [integral_finsetSum _ fun ε _ => i4 ε]
    simpa using Finset.sum_le_card_nsmul _ _ _ hx
  have hx'' : 1 / q * (1 / 2) ^ D * ∫ ω, ∑ ε : Fin D → Bool, E.indicator 1 ω * F ω *
      xA B A ρ s (fun i => a * sg ε i) ω ^ 2 ∂P ≤ q * (k₃ * c) := by
    calc _ ≤ 1 / q * (1 / 2) ^ D * (((Finset.univ : Finset (Fin D → Bool)).card : ℝ) *
          (c * (k₃ * q ^ 2))) := mul_le_mul_of_nonneg_left hx' (by positivity)
      _ = ((1 / 2 : ℝ) ^ D * ((Finset.univ : Finset (Fin D → Bool)).card : ℝ)) *
          (1 / q * (c * (k₃ * q ^ 2))) := by ring
      _ = _ := by rw [card_signs]; field_simp
  have hy := mul_le_mul_of_nonneg_left (hfar s hs E hE Y hY c hP) (show 0 ≤ q * k₂ by positivity)
  have e6 : q * ((k₁ + k₂ * Kf + k₃) * c) =
    q * k₁ * c + (q * k₂ * (Kf * c) + q * (k₃ * c)) := by ring
  rw [e6]
  exact add_le_add_right (add_le_add_right (add_le_add hy hx'') _) _

/-- The upper bound for the total gain at two amplitudes on an event where the evidence is bounded
and the conditional mean is at least `exp(-Y² / 2)`. -/
theorem gain_upper {a b ρ M δ R₁ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hρ : 0 < ρ ∧ ρ < 1) (hδ : 0 < δ)
    (hδ1 : δ < 1) : ∃ K : ℝ, 0 ≤ K ∧ ∀ s : ℝ≥0, s < 1 →
      ∀ E, MeasurableSet[past (Sum.elim B A) s] E → (∀ ω ∈ E, ∀ i, |evid B A ρ s ω i| ≤ M) →
      ∀ Y, 0 < Y → √(1 - (s : ℝ)) * ((1 + δ) / (1 - δ) * Y) ≤ R₁ →
      ∀ F, IsBrownianPayoff P B A α F →
      P.real E * Real.exp (-Y ^ 2 / 2) ≤ ∫ ω, E.indicator 1 ω * F ω ∂P →
      ∀ T : ℝ, 0 ≤ T → (∀ ω ∈ E, ∀ x ∈ ball1 D,
        gA ρ a (evid B A ρ s ω) (√(1 - (s : ℝ)) * ((1 + δ) / (1 - δ) * Y)) x +
        gA ρ b (evid B A ρ s ω) (√(1 - (s : ℝ)) * ((1 + δ) / (1 - δ) * Y)) x ≤ T) →
      ∫ ω, E.indicator 1 ω * F ω * (ch a (evid B A ρ 1 ω) - ch a (evid B A ρ s ω)) ∂P +
      ∫ ω, E.indicator 1 ω * F ω * (ch b (evid B A ρ 1 ω) - ch b (evid B A ρ s ω)) ∂P ≤
        √(1 - (s : ℝ)) * (((1 + δ) / (1 - δ) * Y) * T + K) *
          ∫ ω, E.indicator 1 ω * F ω ∂P := by
  obtain ⟨K₁, hK₁, H₁⟩ := gain_upper_one h (α := α) (M := M) (R₁ := R₁) ha hρ hδ hδ1
  obtain ⟨K₂, hK₂, H₂⟩ := gain_upper_one h (α := α) (M := M) (R₁ := R₁) hb hρ hδ hδ1
  refine ⟨K₁ + K₂, by positivity, fun s hs E hE hM Y hY hR F hF hP T hT hg => ?_⟩
  obtain ⟨i1, h1⟩ := H₁ s hs E hE hM Y hY.le hR F hF hP
  obtain ⟨i2, h2⟩ := H₂ s hs E hE hM Y hY.le hR F hF hP
  have : IsProbabilityMeasure P := h.independent.isProbabilityMeasure
  set R := √(1 - (s : ℝ)) * ((1 + δ) / (1 - δ) * Y) with hRdef
  have hsr : 0 < √(1 - (s : ℝ)) := Real.sqrt_pos.2 (one_sub_pos hs)
  have hR0 : 0 < R := by
    have : 0 < 1 - δ := by linarith
    positivity
  have h3 : ∫ ω, (E.indicator 1 ω * F ω * ((far B s R)ᶜ.indicator 1 ω *
        (ch a (zB B A ρ s ω) - ch a (evid B A ρ s ω))) +
      E.indicator 1 ω * F ω * ((far B s R)ᶜ.indicator 1 ω *
        (ch b (zB B A ρ s ω) - ch b (evid B A ρ s ω)))) ∂P ≤
      ∫ ω, R * T * (E.indicator 1 ω * F ω) ∂P := by
    refine integral_mono_ae (i1.add i2)
      (((memLp_ind_mul h hE (hF.memLp h)).integrable (by norm_num)).const_mul _) ?_
    filter_upwards [ind_mul_unit (P := P) E hF.1] with ω hω
    by_cases hωE : ω ∈ E
    · by_cases hωf : ω ∈ far B s R
      · rw [Set.indicator_of_notMem (s := (far B s R)ᶜ) (by simpa using hωf)]
        simp only [zero_mul, mul_zero, add_zero]
        exact mul_nonneg (by positivity) hω.1
      · rw [Set.indicator_of_mem (s := (far B s R)ᶜ) (by simpa using hωf)]
        have hn : nB B s ω ≤ R := not_lt.1 hωf
        set x : Fin D → ℝ := fun i => (B i 1 ω - B i s ω) / R with hx
        have hxb : x ∈ ball1 D := by
          have h5 : ∑ i, x i ^ 2 = (nB B s ω) ^ 2 / R ^ 2 := by
            rw [nB, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _), Finset.sum_div]
            exact Finset.sum_congr rfl fun i _ => by rw [hx]; ring
          change ∑ i, x i ^ 2 ≤ 1
          rw [h5, div_le_one (by positivity)]
          exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hn 2
        have h6 : ∀ c, ch c (zB B A ρ s ω) - ch c (evid B A ρ s ω) =
            R * gA ρ c (evid B A ρ s ω) R x := fun c => by
          rw [mul_gA]
          congr 2
          funext i
          simp only [zB, hx]; field_simp
        rw [h6, h6]
        simp only [Pi.one_apply, one_mul]
        have h7 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hg ω hωE x hxb) hR0.le) hω.1
        calc _ = E.indicator 1 ω * F ω * (R * (gA ρ a (evid B A ρ s ω) R x +
              gA ρ b (evid B A ρ s ω) R x)) := by ring
          _ ≤ _ := h7
          _ = _ := by ring
    · rw [Set.indicator_of_notMem hωE]; simp
  rw [integral_add i1 i2, integral_const_mul] at h3
  calc _ ≤ _ := add_le_add h1 h2
    _ ≤ R * T * (∫ ω, E.indicator 1 ω * F ω ∂P) +
        √(1 - (s : ℝ)) * ((K₁ + K₂) * ∫ ω, E.indicator 1 ω * F ω ∂P) := by linarith
    _ = _ := by rw [hRdef]; ring

end MartingalePowerUnknownTickSizesSynthesis
