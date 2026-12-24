/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module


public import MartingalePowerUnknownTickSizesSynthesis.FirstOrder

/-!
# The optimizer is binary and unique
-/

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace MartingalePowerUnknownTickSizesSynthesis

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

variable {D : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {B A : Fin D → ℝ≥0 → Ω → ℝ}
  {α : ℝ}

/-- The mean against the averaged weight is the average of the means. -/
theorem integral_mix [IsProbabilityMeasure P] {b : ℝ} {π : Measure ℝ} [IsProbabilityMeasure π]
    (hb : ∀ᵐ u ∂π, amp D u ≤ b) {Z : Ω → Fin D → ℝ} (hZ : Measurable Z)
    (hc : Integrable (fun ω => ch b (Z ω)) P) {G : Ω → ℝ} (hG : AEStronglyMeasurable G P)
    (hG1 : ∀ᵐ ω ∂P, 0 ≤ G ω ∧ G ω ≤ 1) :
    ∫ ω, G ω * likMix π (Z ω) ∂P = ∫ u, ∫ ω, G ω * lik u (Z ω) ∂P ∂π ∧
      Integrable (fun u => ∫ ω, G ω * lik u (Z ω) ∂P) π := by
  have h1 : ∀ᵐ p : Ω × ℝ ∂(P.prod π), 0 ≤ G p.1 ∧ G p.1 ≤ 1 :=
    Measure.quasiMeasurePreserving_fst.ae hG1
  have h2 : ∀ᵐ p : Ω × ℝ ∂(P.prod π), amp D p.2 ≤ b := Measure.quasiMeasurePreserving_snd.ae hb
  have a1 : AEStronglyMeasurable (fun p : Ω × ℝ => G p.1) (P.prod π) := hG.comp_fst
  have a2 : AEStronglyMeasurable (fun p : Ω × ℝ => lik p.2 (Z p.1)) (P.prod π) := by
    have m1 : Measurable fun p : Ω × ℝ => Z p.1 := hZ.comp measurable_fst
    have m2 : Measurable fun p : Ω × ℝ => ((p.2, Z p.1) : ℝ × (Fin D → ℝ)) :=
      measurable_snd.prodMk m1
    have m3 : Measurable fun p : ℝ × (Fin D → ℝ) => lik p.1 p.2 := continuous_lik.measurable
    exact (m3.comp m2).aestronglyMeasurable
  have hbd : Integrable (fun p : Ω × ℝ => ch b (Z p.1)) (P.prod π) := hc.comp_fst π
  have a3 : Integrable (fun p : Ω × ℝ => G p.1 * lik p.2 (Z p.1)) (P.prod π) := by
    refine hbd.mono (a1.mul a2) ?_
    filter_upwards [h1, h2] with p h3 h4
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h3.1 (lik_pos _ _).le),
      abs_of_pos (ch_pos _ _)]
    exact (mul_le_of_le_one_left (lik_pos _ _).le h3.2).trans (lik_le h4 _)
  refine ⟨?_, a3.integral_prod_right⟩
  have e : ∫ ω, G ω * likMix π (Z ω) ∂P = ∫ ω, ∫ u, G ω * lik u (Z ω) ∂π ∂P := by
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    exact (integral_const_mul (G ω) fun u => lik u (Z ω)).symm
  rw [e]
  exact integral_integral_swap (f := fun ω u => G ω * lik u (Z ω)) a3

theorem ind_mul_unit (E : Set Ω) {F : Ω → ℝ} (hF : ∀ᵐ ω ∂P, 0 ≤ F ω ∧ F ω ≤ 1) :
    ∀ᵐ ω ∂P, 0 ≤ E.indicator (1 : Ω → ℝ) ω * F ω ∧ E.indicator (1 : Ω → ℝ) ω * F ω ≤ 1 :=
  hF.mono fun ω hω => by
    by_cases h : ω ∈ E
    · simp only [Set.indicator_of_mem h, Pi.one_apply, one_mul]; exact hω
    · simp [Set.indicator_of_notMem h]

theorem chebyshev [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : MemLp X 2 P) {ε : ℝ} (hε : 0 < ε) :
    P.real {ω | ε ≤ |X ω|} ≤ nrm P X ^ 2 / ε ^ 2 := by
  rw [nrm_sq, le_div_iff₀ (by positivity), mul_comm]
  have h1 := mul_meas_ge_le_integral_of_nonneg (μ := P) (f := fun ω => X ω ^ 2)
    (Eventually.of_forall fun ω => sq_nonneg _) hX.integrable_sq (ε ^ 2)
  refine le_trans (le_of_eq ?_) h1
  congr 2
  ext ω
  simp only [Set.mem_ofPred_eq]
  rw [← sq_abs (X ω)]
  exact (pow_le_pow_iff_left₀ hε.le (abs_nonneg _) two_ne_zero).symm

variable (h : IsBrownianFamily (Sum.elim B A) P)
include h

/-- For an optimal payoff, a bound for the probability that at time `s` the conditional mean lies in
`[ε, 1 - ε]` and the signed coordinate `σ * Z_s i` of the evidence is at least `δ`. -/
theorem undecided_small {K : Set ℝ} (hK : IsCompact K) (hpos : ∀ u ∈ K, 0 < u) {ρ : ℝ}
    (hρ : 0 < ρ ∧ ρ < 1) {π : Measure ℝ} (hπ : IsStrengthLaw K π) {F : Ω → ℝ}
    (hF : IsBrownianPayoff P B A α F)
    (hopt : ∀ F', IsBrownianPayoff P B A α F' → ∫ ω, F' ω * likMix π (evid B A ρ 1 ω) ∂P ≤
      ∫ ω, F ω * likMix π (evid B A ρ 1 ω) ∂P)
    (i : Fin D) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ≥0, s < 1 →
      P.real {ω | (ε ≤ cm P B A s F ω ∧ cm P B A s F ω ≤ 1 - ε) ∧ δ ≤ σ * evid B A ρ s ω i} ≤
        C * (nrm P (fun ω => F ω - cm P B A s F ω) + √(1 - (s : ℝ))) := by
  have : IsProbabilityMeasure P := h.independent.isProbabilityMeasure
  have := hπ.1
  have hD : 0 < (D : ℝ) := by exact_mod_cast i.pos
  obtain ⟨b, hb0, hb⟩ := exists_amp_bound (D := D) hK
  have hKne : K.Nonempty := by
    by_contra hne
    rw [Set.not_nonempty_iff_eq_empty] at hne
    have h1 := hπ.2
    rw [hne, Set.compl_empty, measure_univ] at h1
    exact one_ne_zero h1
  obtain ⟨u₀, hu₀, hmin⟩ := hK.exists_isMinOn hKne continuousOn_id
  have ha₀ : 0 < amp D u₀ := by
    have := hpos u₀ hu₀; unfold amp; positivity
  have hamp : ∀ u ∈ K, amp D u₀ ≤ amp D u := fun u hu => amp_mono (hmin hu)
  obtain ⟨κ', hκ'0, hκ'⟩ := exists_tilt_bound hε
  set κ := amp D u₀ * Real.sinh (amp D u₀ * δ) with hκ
  have hκ0 : 0 < κ := mul_pos ha₀ (Real.sinh_pos_iff.2 (by positivity))
  set c₀ := Real.exp (-(D : ℝ) * b ^ 2 / 2) with hc₀
  have hc₀0 : 0 < c₀ := Real.exp_pos _
  have hKp : 0 ≤ mvK D b := by unfold mvK; positivity
  refine ⟨mvK D b / (c₀ * (ρ * (κ * κ'))), by have := hρ.1; positivity, fun s hs => ?_⟩
  set C := cm P B A s F with hC
  set E := {ω | (ε ≤ C ω ∧ C ω ≤ 1 - ε) ∧ δ ≤ σ * evid B A ρ s ω i} with hE'
  have mC : Measurable[past (Sum.elim B A) s] C := measurable_cm s F
  have mz : Measurable[past (Sum.elim B A) s] (evid B A ρ s) :=
    measurable_past_evid (B := B) (A := A) (t := s) (s := s) ρ le_rfl
  have hE : MeasurableSet[past (Sum.elim B A) s] E := by
    have m1 : MeasurableSet[past (Sum.elim B A) s] (C ⁻¹' Set.Icc ε (1 - ε)) := mC measurableSet_Icc
    have m2 : MeasurableSet[past (Sum.elim B A) s]
        ((fun ω => σ * evid B A ρ s ω i) ⁻¹' Set.Ici δ) :=
      (((measurable_pi_apply i).comp mz).const_mul σ) measurableSet_Ici
    exact MeasurableSet.inter m1 m2
  have hr := one_sub_pos hs
  set r := 1 - (s : ℝ) with hrdef
  set e : Fin D → ℝ := Pi.single i σ with hedef
  have he : ∑ j, e j ^ 2 = 1 := by
    rw [hedef, Finset.sum_eq_single i]
    · rw [Pi.single_eq_same]; rcases hσ with rfl | rfl <;> norm_num
    · intro j _ hj; rw [Pi.single_eq_of_ne hj]; norm_num
    · simp
  set Y := Yt P B A s F e with hY
  have hY01 : ∀ᵐ ω ∂P, 0 ≤ Y ω ∧ Y ω ≤ 1 := Eventually.of_forall fun ω => thr_unit _ _
  have hY2 : MemLp Y 2 P := memLp_Yt h e
  have hF2 : MemLp F 2 P := hF.memLp h
  have hC2 : MemLp C 2 P := memLp_cm h hF s
  have hbae := (ae_mem_of_strengthLaw hπ).mono hb
  set η := nrm P (fun ω => F ω - C ω) with hη
  -- optimality on the event
  have h1 := optimal_gain h (memLp_likMix h hbae ρ 1 (p := 2) ENNReal.ofNat_ne_top) hopt hF hs he hE
  rw [sub_self, zero_add] at h1
  have hZ := measurable_evid h ρ 1
  have hch : Integrable (fun ω => ch b (evid B A ρ 1 ω)) P :=
    (memLp_ch_evid h ρ 1 b ENNReal.one_ne_top).integrable le_rfl
  obtain ⟨f1, f2⟩ := integral_mix hbae hZ hch (memLp_ind_mul h hE hY2).aestronglyMeasurable
    (ind_mul_unit E hY01)
  obtain ⟨g1, g2⟩ := integral_mix hbae hZ hch (memLp_ind_mul h hE hF2).aestronglyMeasurable
    (ind_mul_unit E hF.1)
  rw [f1, g1] at h1
  -- the bound at one strength
  have key : ∀ u ∈ K, ∫ ω, E.indicator 1 ω * F ω * lik u (evid B A ρ 1 ω) ∂P -
      ∫ ω, E.indicator 1 ω * Y ω * lik u (evid B A ρ 1 ω) ∂P ≤
      mvK D b * √r * (η + √r) - c₀ * (ρ * √r * (κ * κ' * P.real E)) := by
    intro u hu
    set a := amp D u with ha
    have ha0 : 0 ≤ a := amp_nonneg u
    have c2 : ∀ t : ℝ≥0, MemLp (fun ω => ch a (evid B A ρ t ω)) 2 P := fun t =>
      memLp_ch_evid h ρ t a ENNReal.ofNat_ne_top
    set c := Real.exp (-(D : ℝ) * a ^ 2 / 2) with hc
    have hc1 : c ≤ 1 := by
      rw [hc, Real.exp_le_one_iff]; nlinarith [mul_nonneg hD.le (sq_nonneg a)]
    have hc0 : c₀ ≤ c := by
      rw [hc₀, hc, Real.exp_le_exp]
      have : a ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ ha0 (hb u hu) 2
      nlinarith
    have e1 : ∀ G : Ω → ℝ, ∫ ω, G ω * lik u (evid B A ρ 1 ω) ∂P =
        c * ∫ ω, G ω * ch a (evid B A ρ 1 ω) ∂P := fun G => by
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
      simp only [lik_eq]; ring
    have h2 := first_order_gain h hρ.1.le ha0 hF hs i hσ hE hκ0.le hκ'0.le
      (fun ω hω => sl_ge ha₀ (hamp u hu) hδ hσ i hω.2) (fun ω hω => hκ' _ hω.1.1 hω.1.2)
    -- the move of the weight against the payoff
    have h3 : ∫ ω, E.indicator 1 ω * F ω * ch a (evid B A ρ 1 ω) ∂P -
        ∫ ω, E.indicator 1 ω * F ω * ch a (evid B A ρ s ω) ∂P ≤ mvK D b * √r * (η + √r) := by
      have j1 := memLp_ind_mul h hE hF2
      have j2 := memLp_ind_mul h hE hC2
      have j3 := memLp_ind_mul h hE (hF2.sub hC2)
      have d2 : MemLp (fun ω => ch a (evid B A ρ 1 ω) - ch a (evid B A ρ s ω)) 2 P :=
        (c2 1).sub (c2 s)
      rw [← integral_sub (integrable_mul' j1 (c2 1)) (integrable_mul' j1 (c2 s))]
      have e2 : (fun ω => E.indicator (1 : Ω → ℝ) ω * F ω * ch a (evid B A ρ 1 ω) -
          E.indicator (1 : Ω → ℝ) ω * F ω * ch a (evid B A ρ s ω)) = fun ω =>
          E.indicator (1 : Ω → ℝ) ω * (F - C) ω *
            (ch a (evid B A ρ 1 ω) - ch a (evid B A ρ s ω)) +
          E.indicator (1 : Ω → ℝ) ω * C ω *
            (ch a (evid B A ρ 1 ω) - ch a (evid B A ρ s ω)) := by
        ext ω; simp only [Pi.sub_apply]; ring
      rw [e2, integral_add (integrable_mul' j3 d2) (integrable_mul' j2 d2)]
      have k1 := (le_abs_self _).trans (abs_integral_mul_le j3 d2)
      have k2 := integral_ch_sub_le h (by nlinarith [hρ.1, hρ.2] : ρ ^ 2 ≤ 1) ha0 (hb u hu) hs.le
        ((measurable_ind h hE).mul mC) (ind_mul_unit E (cm_unit h hF s))
      have k3 := nrm_ch_sub_le h (by nlinarith [hρ.1, hρ.2] : ρ ^ 2 ≤ 1) ha0 (hb u hu) hs.le
      have k4 : nrm P (fun ω => E.indicator (1 : Ω → ℝ) ω * (F - C) ω) ≤ η := by
        refine nrm_le_of_sq_le (hF2.sub hC2).integrable_sq (Eventually.of_forall fun ω => ?_)
        rw [mul_pow]
        have := ind_unit h E ω
        exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ this.1 this.2)
      have k5 : nrm P (fun ω => E.indicator (1 : Ω → ℝ) ω * (F - C) ω) *
          nrm P (fun ω => ch a (evid B A ρ 1 ω) - ch a (evid B A ρ s ω)) ≤ η * (mvK D b * √r) :=
        mul_le_mul k4 k3 (nrm_nonneg _) (nrm_nonneg _)
      have k6 : √r * √r = r := Real.mul_self_sqrt hr.le
      have k7 : mvK D b * √r * (η + √r) = η * (mvK D b * √r) + mvK D b * (√r * √r) := by ring
      rw [k7, k6]
      exact add_le_add (k1.trans k5) k2
    have h4 : 0 ≤ mvK D b * √r * (η + √r) := by
      have := nrm_nonneg (P := P) (fun ω => F ω - C ω); positivity
    have h5 : 0 ≤ ρ * √r * (κ * κ' * P.real E) := by
      have := hρ.1; have := measureReal_nonneg (μ := P) (s := E); positivity
    rw [e1, e1, ← mul_sub]
    have h6 : ∫ ω, E.indicator 1 ω * F ω * ch a (evid B A ρ 1 ω) ∂P -
        ∫ ω, E.indicator 1 ω * Y ω * ch a (evid B A ρ 1 ω) ∂P ≤
        mvK D b * √r * (η + √r) - ρ * √r * (κ * κ' * P.real E) := by linarith
    have hcp : 0 < c := Real.exp_pos _
    calc _ ≤ c * (mvK D b * √r * (η + √r) - ρ * √r * (κ * κ' * P.real E)) :=
          mul_le_mul_of_nonneg_left h6 hcp.le
      _ = c * (mvK D b * √r * (η + √r)) - c * (ρ * √r * (κ * κ' * P.real E)) := by ring
      _ ≤ _ := sub_le_sub (mul_le_of_le_one_left h4 hc1) (mul_le_mul_of_nonneg_right hc0 h5)
  have h7 := integral_mono_ae (g2.sub f2) (integrable_const _)
    ((ae_mem_of_strengthLaw hπ).mono key)
  simp only [Pi.sub_apply, integral_const, probReal_univ, one_smul] at h7
  rw [integral_sub g2 f2] at h7
  have h8 : c₀ * (ρ * √r * (κ * κ' * P.real E)) ≤ mvK D b * √r * (η + √r) := by linarith
  have hsr : 0 < √r := Real.sqrt_pos.2 hr
  have h9 : c₀ * (ρ * (κ * κ')) * P.real E ≤ mvK D b * (η + √r) := by
    refine le_of_mul_le_mul_left ?_ hsr
    calc _ = c₀ * (ρ * √r * (κ * κ' * P.real E)) := by ring
      _ ≤ _ := h8
      _ = _ := by ring
  have h10 : 0 < c₀ * (ρ * (κ * κ')) := by have := hρ.1; positivity
  rw [div_mul_eq_mul_div, le_div_iff₀ h10, mul_comm]
  exact h9

end MartingalePowerUnknownTickSizesSynthesis
