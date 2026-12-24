/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module


public import MartingalePowerUnknownTickSizesSynthesis.GapIndep

/-!
# The conditional mean of an optimal payoff is not too small

Let `0 < α < 1`, `ρ > 0`, `a > 0`, and let `F` be optimal for the weight with amplitude `a`. For every
`M ≥ 0` and `p > 0` there is a `Λ` with the following property. For every `s < 1`, some cutoff
`cs > 0` with `(1 - s) log(1 / cs) ≤ Λ` is so low that the evidence has a given coordinate of size at
most `M` and the conditional mean is at most `cs` only with probability at most `p`. Otherwise moving
a little capital to that event would pay.
-/

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace MartingalePowerUnknownTickSizesSynthesis

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

variable {D : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {B A : Fin D → ℝ≥0 → Ω → ℝ}
  {α : ℝ} (h : IsBrownianFamily (Sum.elim B A) P)
include h

/-- On an event where the conditional mean is at most `δ ^ 2`, a payoff collects at most `δ` times
the norm of the weight. -/
theorem integral_ind_mul_le {F ℓ : Ω → ℝ} (hF : IsBrownianPayoff P B A α F) {s : ℝ≥0} {E : Set Ω}
    (hE : MeasurableSet[past (Sum.elim B A) s] E) {δ : ℝ} (hδ : 0 ≤ δ)
    (hC : ∀ ω ∈ E, cm P B A s F ω ≤ δ ^ 2) (hℓ : MemLp ℓ 2 P) :
    ∫ ω, E.indicator 1 ω * F ω * ℓ ω ∂P ≤ δ * nrm P ℓ := by
  have : IsProbabilityMeasure P := h.independent.isProbabilityMeasure
  have hF2 : MemLp F 2 P := hF.memLp h
  have j := memLp_ind_mul h hE hF2
  refine (le_abs_self _).trans ((abs_integral_mul_le j hℓ).trans ?_)
  refine mul_le_mul_of_nonneg_right ?_ (nrm_nonneg _)
  have k3 : ∫ ω, (E.indicator (1 : Ω → ℝ) ω * F ω) ^ 2 ∂P ≤
      ∫ ω, E.indicator (1 : Ω → ℝ) ω * F ω ∂P := by
    refine integral_mono_ae j.integrable_sq (j.integrable (by norm_num))
      ((ind_mul_unit E hF.1).mono fun ω hω => ?_)
    simp only; nlinarith [hω.1, hω.2]
  have k2 : ∫ ω, (E.indicator (1 : Ω → ℝ) ω * F ω) ^ 2 ∂P ≤ δ ^ 2 := by
    refine k3.trans ?_
    rw [← integral_mul_cm h hF2 (measurable_ind h hE) (by
      simpa using memLp_ind_mul h hE (memLp_const (1 : ℝ)))]
    have k4 := integral_mono_ae ((memLp_ind_mul h hE (memLp_cm h hF s)).integrable
      (by norm_num)) (integrable_const (δ ^ 2)) (Eventually.of_forall fun ω => by
        by_cases hω : ω ∈ E
        · simp only [Set.indicator_of_mem hω, Pi.one_apply, one_mul]; exact hC ω hω
        · simp only [Set.indicator_of_notMem hω, zero_mul]; positivity)
    simpa using k4
  exact (Real.sqrt_le_sqrt k2).trans (by rw [Real.sqrt_sq hδ])

theorem low_rare (hα : 0 < α ∧ α < 1) {ρ a : ℝ} (hρ : 0 < ρ) (ha : 0 < a) (i : Fin D) {F : Ω → ℝ}
    (hF : IsBrownianPayoff P B A α F)
    (hopt : ∀ F', IsBrownianPayoff P B A α F' →
      ∫ ω, F' ω * ch a (evid B A ρ 1 ω) ∂P ≤ ∫ ω, F ω * ch a (evid B A ρ 1 ω) ∂P)
    {M p : ℝ} (hM : 0 ≤ M) (hp : 0 < p) :
    ∃ Λ : ℝ, ∀ s : ℝ≥0, s < 1 → ∃ cs : ℝ, 0 < cs ∧ (1 - (s : ℝ)) * Real.log (1 / cs) ≤ Λ ∧
      P.real {ω | |evid B A ρ s ω i| ≤ M ∧ cm P B A s F ω ≤ cs} ≤ p := by
  have : IsProbabilityMeasure P := h.independent.isProbabilityMeasure
  have c2 : MemLp (fun ω => ch a (evid B A ρ 1 ω)) 2 P := memLp_ch_evid h ρ 1 a ENNReal.ofNat_ne_top
  set K₀ := ∫ ω, ch a (evid B A ρ 1 ω) ∂P with hK₀
  set K₁ := nrm P fun ω => ch a (evid B A ρ 1 ω) with hK₁
  have hK₀0 : 0 ≤ K₀ := integral_nonneg fun ω => (ch_pos _ _).le
  have hK₁0 : 0 ≤ K₁ := nrm_nonneg _
  set T := (2 * K₀ + K₁) / (α * p) with hT
  have hT0 : 0 ≤ T := by have := hα.1; positivity
  set γ₀ := (T / a + M) / ρ with hγ₀
  have hγ₀0 : 0 ≤ γ₀ := by positivity
  refine ⟨2 * (Real.log 6 + Real.log (1 / α)) + (γ₀ + 1) ^ 2, fun s hs => ?_⟩
  have hr := one_sub_pos hs
  have hr1 := one_sub_le_one s
  set r := 1 - (s : ℝ) with hrd
  have hsr : 0 < √r := Real.sqrt_pos.2 hr
  have hsr1 : √r ≤ 1 := Real.sqrt_le_one.2 hr1
  set x := γ₀ / √r with hx
  have hx0 : 0 ≤ x := by positivity
  set η := (1 - Phi x) / 2 with hη
  have hη0 : 0 < η := by have := Phi_lt_one x; rw [hη]; linarith
  have hη1 : η ≤ 1 := by have := Phi_pos x; rw [hη]; linarith
  have hηα : 0 < η * α := mul_pos hη0 hα.1
  have hηα1 : η * α ≤ η := mul_le_of_le_one_right hη0.le hα.2.le
  refine ⟨(η * α) ^ 2, by positivity, ?_, ?_⟩
  · -- the size of the bound
    have h1 : Real.exp (-(x + 1) ^ 2 / 2) / 6 ≤ η := by
      have := tail_ge hx0; rw [hη]; linarith
    have h2 : Real.log (1 / η) ≤ Real.log 6 + (x + 1) ^ 2 / 2 := by
      have h3 : 1 / η ≤ 6 * Real.exp ((x + 1) ^ 2 / 2) := by
        rw [div_le_iff₀ hη0]
        have h4 := mul_le_mul_of_nonneg_left h1
          (show 0 ≤ 6 * Real.exp ((x + 1) ^ 2 / 2) by positivity)
        refine le_trans (le_of_eq ?_) h4
        have h5 : Real.exp ((x + 1) ^ 2 / 2) * Real.exp (-(x + 1) ^ 2 / 2) = 1 := by
          rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
        calc (1 : ℝ) = Real.exp ((x + 1) ^ 2 / 2) * Real.exp (-(x + 1) ^ 2 / 2) := h5.symm
          _ = _ := by ring
      have h4 := Real.log_le_log (by positivity) h3
      rwa [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp] at h4
    have h5 : Real.log (1 / (η * α) ^ 2) = 2 * (Real.log (1 / η) + Real.log (1 / α)) := by
      rw [← Real.log_mul (by positivity) (by have := hα.1; positivity)]
      rw [show 1 / (η * α) ^ 2 = (1 / η * (1 / α)) ^ 2 by
        have := hα.1; field_simp, Real.log_pow]
      push_cast; ring
    rw [h5]
    have h6 : 0 ≤ Real.log (1 / α) := Real.log_nonneg (by
      rw [le_div_iff₀ hα.1]; linarith [hα.2])
    have h7 : 0 ≤ Real.log 6 := Real.log_nonneg (by norm_num)
    have h8 : r * (x + 1) ^ 2 ≤ (γ₀ + 1) ^ 2 := by
      have h9 : r * (x + 1) ^ 2 = (γ₀ + √r) ^ 2 := by
        have h10 : r = √r ^ 2 := (Real.sq_sqrt hr.le).symm
        calc r * (x + 1) ^ 2 = √r ^ 2 * (x + 1) ^ 2 := by rw [← h10]
          _ = (√r * x + √r) ^ 2 := by ring
          _ = _ := by rw [hx, mul_div_cancel₀ _ hsr.ne']
      rw [h9]; gcongr
    have h9 : r * (2 * (Real.log 6 + Real.log (1 / α))) ≤ 2 * (Real.log 6 + Real.log (1 / α)) :=
      mul_le_of_le_one_left (by positivity) hr1
    calc r * (2 * (Real.log (1 / η) + Real.log (1 / α))) ≤
          r * (2 * (Real.log 6 + (x + 1) ^ 2 / 2 + Real.log (1 / α))) := by gcongr
      _ = r * (2 * (Real.log 6 + Real.log (1 / α))) + r * (x + 1) ^ 2 := by ring
      _ ≤ _ := add_le_add h9 h8
  -- the event
  set E := {ω | |evid B A ρ s ω i| ≤ M ∧ cm P B A s F ω ≤ (η * α) ^ 2} with hEd
  have mz : Measurable[past (Sum.elim B A) s] (evid B A ρ s) :=
    measurable_past_evid (B := B) (A := A) (t := s) (s := s) ρ le_rfl
  have hE : MeasurableSet[past (Sum.elim B A) s] E := by
    have m1 : MeasurableSet[past (Sum.elim B A) s] ((fun ω => evid B A ρ s ω i) ⁻¹' Set.Icc (-M) M) :=
      ((measurable_pi_apply i).comp mz) measurableSet_Icc
    have m2 : MeasurableSet[past (Sum.elim B A) s] (cm P B A s F ⁻¹' Set.Iic ((η * α) ^ 2)) :=
      (measurable_cm s F) measurableSet_Iic
    have : E = ((fun ω => evid B A ρ s ω i) ⁻¹' Set.Icc (-M) M) ∩
        (cm P B A s F ⁻¹' Set.Iic ((η * α) ^ 2)) := by
      ext ω; simp only [hEd, Set.mem_ofPred_eq, abs_le]; rfl
    rw [this]; exact MeasurableSet.inter m1 m2
  -- the competitor starts from a mixture with the constant payoff
  set F₁ : Ω → ℝ := fun ω => (1 - η) * F ω + η * α with hF₁d
  have hF₁ : IsBrownianPayoff P B A α F₁ :=
    payoff_average h hF (payoff_const h ⟨hα.1.le, hα.2.le⟩) hη0.le hη1
  set e : Fin D → ℝ := Pi.single i 1 with hed
  have he : ∑ j, e j ^ 2 = 1 := by
    rw [hed, Finset.sum_eq_single i]
    · simp
    · intro j _ hj; rw [Pi.single_eq_of_ne hj]; norm_num
    · simp
  have hF2 : MemLp F 2 P := hF.memLp h
  have hF12 : MemLp F₁ 2 P := hF₁.memLp h
  have hC1 : cm P B A s F₁ =ᵐ[P] fun ω => (1 - η) * cm P B A s F ω + η * α := by
    have hFi : Integrable F P := hF2.integrable (by norm_num)
    have e1 := condExp_add (m := past (Sum.elim B A) s) (hFi.const_mul (1 - η))
      (integrable_const (η * α))
    have e2 : P[fun x => (1 - η) * F x | past (Sum.elim B A) s] =ᵐ[P]
        fun ω => (1 - η) * cm P B A s F ω := condExp_smul (μ := P) (1 - η) F (past (Sum.elim B A) s)
    rw [condExp_const (h.past_le s)] at e1
    filter_upwards [e1, e2] with ω h1 h2
    rw [cm]
    refine Eq.trans ?_ (h1.trans ?_)
    · rfl
    · rw [Pi.add_apply, h2]
  set Y := Yt P B A s F₁ e with hYd
  have hY2 : MemLp Y 2 P := memLp_Yt h e
  -- the lower bound for the gain
  have low : ∀ᵐ ω ∂P, E.indicator 1 ω * Y ω * T ≤
      E.indicator 1 ω * Y ω * ch a (zdir B A ρ s e ω) := by
    filter_upwards [hC1, cm_unit h hF s] with ω h1 h2
    by_cases hω : ω ∈ E
    · simp only [Set.indicator_of_mem hω, Pi.one_apply, one_mul]
      have h3 : cm P B A s F₁ ω ≤ 2 * (η * α) := by
        rw [h1]
        have h4 : cm P B A s F ω ≤ (η * α) ^ 2 := hω.2
        have h5 : (η * α) ^ 2 ≤ η * α := by nlinarith
        nlinarith [h2.1]
      have h4 : 0 < cm P B A s F₁ ω := by
        rw [h1]; have := mul_nonneg (sub_nonneg.2 hη1) h2.1; linarith
      have h5 : cm P B A s F₁ ω < 1 - Phi x := by
        have : 2 * (η * α) < 2 * η := by nlinarith [hα.2]
        have : 2 * η = 1 - Phi x := by rw [hη]; ring
        linarith
      have h6 : cm P B A s F₁ ω < 1 := by linarith [Phi_pos x]
      rw [hYd, Yt, thr_eq h4 h6]
      split_ifs with h7
      · rw [one_mul, one_mul]
        have h8 := (cut_lt_iff h4 h6 x).2 h5
        have h9 : γ₀ < dB B A s e ω := by
          have h10 := h8.trans h7
          rwa [hx, div_lt_div_iff_of_pos_right hsr] at h10
        have h11 : T / a ≤ zdir B A ρ s e ω i := by
          have h12 : -M ≤ evid B A ρ s ω i := (abs_le.1 hω.1).1
          have h13 : ρ * γ₀ = T / a + M := by rw [hγ₀]; field_simp
          have h14 := mul_le_mul_of_nonneg_left h9.le hρ.le
          simp only [zdir, hed, Pi.single_eq_same, mul_one]
          linarith
        have h12 : T ≤ a * zdir B A ρ s e ω i := by
          rw [div_le_iff₀ ha] at h11; linarith
        calc T ≤ Real.cosh T := by
              exact (Real.self_le_sinh_iff.2 hT0).trans (Real.sinh_lt_cosh T).le
          _ ≤ Real.cosh (a * zdir B A ρ s e ω i) := by
              rw [Real.cosh_le_cosh, abs_of_nonneg hT0, abs_of_nonneg (hT0.trans h12)]; exact h12
          _ ≤ ch a (zdir B A ρ s e ω) := by
              rw [ch, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
              exact le_mul_of_one_le_right (Real.cosh_pos _).le
                (Finset.one_le_prod₀ fun _ _ => Real.one_le_cosh _)
      · simp
    · simp only [Set.indicator_of_notMem hω, zero_mul, le_refl]
  have low2 : η * α * P.real E * T ≤
      ∫ ω, E.indicator 1 ω * Y ω * ch a (zdir B A ρ s e ω) ∂P := by
    have i1 : Integrable (fun ω => E.indicator 1 ω * Y ω * T) P :=
      ((memLp_ind_mul h hE hY2).integrable (by norm_num)).mul_const T
    have h1 := integral_mono_ae i1 (integrable_mul' (memLp_ind_mul h hE hY2)
      (memLp_ch_zdir h ρ s e a (p := 2) ENNReal.ofNat_ne_top)) low
    refine le_trans ?_ h1
    rw [integral_mul_const]
    refine mul_le_mul_of_nonneg_right ?_ hT0
    have h2 := integral_Yt h hF₁ hs he (measurable_ind h hE) (by
      simpa using memLp_ind_mul h hE (memLp_const (1 : ℝ)))
    rw [h2]
    have h3 : η * α * P.real E = ∫ ω, E.indicator (fun _ => η * α) ω ∂P := by
      rw [integral_indicator_const _ (h.past_le s _ hE), smul_eq_mul, mul_comm]
    rw [h3]
    refine integral_mono_ae ((integrable_const _).indicator (h.past_le s _ hE))
      ((memLp_ind_mul h hE hF12).integrable (by norm_num)) (hF.1.mono fun ω hω => ?_)
    by_cases hω' : ω ∈ E
    · simp only [Set.indicator_of_mem hω', Pi.one_apply, one_mul, hF₁d]
      have := mul_nonneg (sub_nonneg.2 hη1) hω.1; linarith
    · simp only [Set.indicator_of_notMem hω', zero_mul, le_refl]
  have h1 := (threshold_gain h ρ a F₁ hs.le he hE).trans
    (optimal_gain h c2 hopt hF₁ hs he hE)
  -- the upper bound
  have j0 := integrable_mul' hF2 c2
  have j1 := integrable_mul' hF12 c2
  have j2 : Integrable (fun ω => ch a (evid B A ρ 1 ω)) P := c2.integrable (by norm_num)
  have j3 := integrable_mul' (memLp_ind_mul h hE hF12) c2
  have j4 := integrable_mul' (memLp_ind_mul h hE hF2) c2
  have up1 : ∫ ω, F ω * ch a (evid B A ρ 1 ω) ∂P - ∫ ω, F₁ ω * ch a (evid B A ρ 1 ω) ∂P ≤
      η * K₀ := by
    rw [← integral_sub j0 j1, hK₀, ← integral_const_mul]
    refine integral_mono_ae (j0.sub j1) (j2.const_mul η) (hF.1.mono fun ω hω => ?_)
    have hcp := ch_pos a (evid B A ρ 1 ω)
    simp only [hF₁d]
    have : F ω * ch a (evid B A ρ 1 ω) - ((1 - η) * F ω + η * α) * ch a (evid B A ρ 1 ω) =
        η * ch a (evid B A ρ 1 ω) * (F ω - α) := by ring
    rw [this]
    refine mul_le_of_le_one_right (by positivity) ?_
    linarith [hω.2, hα.1]
  have up2 : ∫ ω, E.indicator 1 ω * F₁ ω * ch a (evid B A ρ 1 ω) ∂P ≤ η * K₁ + η * K₀ := by
    have k1 : ∫ ω, E.indicator 1 ω * F₁ ω * ch a (evid B A ρ 1 ω) ∂P ≤
        ∫ ω, (E.indicator 1 ω * F ω * ch a (evid B A ρ 1 ω) +
          η * ch a (evid B A ρ 1 ω)) ∂P := by
      refine integral_mono_ae j3 (j4.add (j2.const_mul η)) (hF.1.mono fun ω hω => ?_)
      have hcp := ch_pos a (evid B A ρ 1 ω)
      have hi := ind_unit h E ω
      simp only [hF₁d, Pi.add_apply]
      have q1 : (1 - η) * F ω + η * α ≤ F ω + η := by nlinarith [hω.1, hα.2, hα.1]
      have q2 : E.indicator (1 : Ω → ℝ) ω * ((1 - η) * F ω + η * α) ≤
          E.indicator (1 : Ω → ℝ) ω * F ω + η := by
        have := mul_le_mul_of_nonneg_left q1 hi.1
        nlinarith [mul_le_of_le_one_left hη0.le hi.2]
      have := mul_le_mul_of_nonneg_right q2 hcp.le
      linarith
    refine k1.trans ?_
    rw [integral_add j4 (j2.const_mul η), integral_const_mul]
    refine add_le_add ?_ le_rfl
    refine (integral_ind_mul_le h hF hE hηα.le (fun ω hω => hω.2) c2).trans ?_
    exact mul_le_mul_of_nonneg_right hηα1 hK₁0
  have h2 : η * α * P.real E * T ≤ η * (2 * K₀ + K₁) := by linarith
  have h3 : α * P.real E * T ≤ 2 * K₀ + K₁ := by
    refine le_of_mul_le_mul_left ?_ hη0
    linarith
  rcases hT0.eq_or_lt with h4 | h4
  · -- the weight has positive mean
    exfalso
    have h5 : 1 ≤ K₀ := by
      have := integral_mono (integrable_const (1 : ℝ)) j2 fun ω => one_le_ch a _
      simpa using this
    have h6 : 0 < T := by
      have := hα.1; rw [hT]; positivity
    linarith
  · have h5 : 2 * K₀ + K₁ = α * p * T := by
      have := hα.1; rw [hT]; field_simp
    rw [h5] at h3
    have h6 : 0 < α * T := mul_pos hα.1 h4
    nlinarith

end MartingalePowerUnknownTickSizesSynthesis
