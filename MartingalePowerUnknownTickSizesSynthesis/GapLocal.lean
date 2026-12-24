/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module


public import MartingalePowerUnknownTickSizesSynthesis.GapStep
public import MartingalePowerUnknownTickSizesSynthesis.Binary
public import Mathlib.Topology.Sequences

/-!
# Late events on which an optimal payoff has a small conditional mean

Fix two distinct coordinates. A generic point has nonzero values with distinct absolute values there
(`Gen`). For `ρ² ≤ 1`, a binary payoff of level `α < 1` vanishes with positive probability while the
evidence at time one is generic (`exists_generic`). If the conditional mean is only rarely too small,
the two localization lemmas then give late events of positive probability on which the evidence is
close to one generic point and the conditional mean is within a factor two of one small number.
`tight_events` in `Gap.lean` uses them for `0 < α < 1`, `0 < ρ < 1` and a binary payoff that is
optimal for a positive amplitude, and there the small number has a controlled size.
-/

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace MartingalePowerUnknownTickSizesSynthesis

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

variable {D : ℕ}

/-- Points whose coordinates `i₀`, `i₁` are nonzero with distinct absolute values, quantified by
`τ`. -/
def Gen (i₀ i₁ : Fin D) (τ : ℝ) : Set (Fin D → ℝ) :=
  {z | τ ≤ |z i₀| ∧ τ ≤ |z i₁| ∧ τ ≤ |(|z i₀| - |z i₁|)| ∧ ∀ i, |z i| ≤ 1 / τ}

theorem isClosed_Gen (i₀ i₁ : Fin D) (τ : ℝ) : IsClosed (Gen i₀ i₁ τ) := by
  have k1 : ∀ f : (Fin D → ℝ) → ℝ, Continuous f → IsClosed {z | τ ≤ f z} := fun f hf =>
    isClosed_le continuous_const hf
  refine (k1 (fun z => |z i₀|) (by fun_prop)).inter ((k1 (fun z => |z i₁|) (by fun_prop)).inter
    ((k1 (fun z => |(|z i₀| - |z i₁|)|) (by fun_prop)).inter ?_))
  have : {z : Fin D → ℝ | ∀ i, |z i| ≤ 1 / τ} = ⋂ i, {z | |z i| ≤ 1 / τ} := by ext; simp
  change IsClosed {z : Fin D → ℝ | ∀ i, |z i| ≤ 1 / τ}
  rw [this]
  exact isClosed_iInter fun i => isClosed_le (by fun_prop) continuous_const

theorem isCompact_Gen (i₀ i₁ : Fin D) (τ : ℝ) : IsCompact (Gen i₀ i₁ τ) := by
  refine (isCompact_univ_pi fun _ : Fin D => isCompact_Icc (a := -(1 / τ)) (b := 1 / τ)).of_isClosed_subset
    (isClosed_Gen i₀ i₁ τ) fun z hz i _ => ?_
  exact abs_le.1 (hz.2.2.2 i)

theorem Gen_move {i₀ i₁ : Fin D} {τ : ℝ} (h0 : 0 < τ) (h1 : τ ≤ 1) {z z' : Fin D → ℝ}
    (hz : z ∈ Gen i₀ i₁ τ) (hd : ∀ i, |z i - z' i| < τ / 4) : z' ∈ Gen i₀ i₁ (τ / 2) := by
  obtain ⟨a1, a2, a3, a4⟩ := hz
  have hq : ∀ i, |(|z i| - |z' i|)| < τ / 4 := fun i => (abs_abs_sub_abs_le _ _).trans_lt (hd i)
  have b0 := abs_lt.1 (hq i₀)
  have b1 := abs_lt.1 (hq i₁)
  refine ⟨by linarith, by linarith, ?_, fun i => ?_⟩
  · rcases le_abs.1 a3 with h3 | h3
    · exact le_abs.2 (Or.inl (by linarith))
    · exact le_abs.2 (Or.inr (by linarith))
  · have b := abs_lt.1 (hq i)
    have h5 : 1 / (τ / 2) = 1 / τ + 1 / τ := by field_simp; ring
    have h6 : 1 ≤ 1 / τ := by rw [le_div_iff₀ h0]; linarith
    have := a4 i
    rw [h5]; linarith

theorem exists_mem_Gen {i₀ i₁ : Fin D} {z : Fin D → ℝ} (h0 : z i₀ ≠ 0) (h1 : z i₁ ≠ 0)
    (h01 : |z i₀| ≠ |z i₁|) : ∃ n : ℕ, z ∈ Gen i₀ i₁ (1 / ((n : ℝ) + 1)) := by
  set d := min (min |z i₀| |z i₁|) |(|z i₀| - |z i₁|)| with hd
  have hd0 : 0 < d := lt_min (lt_min (abs_pos.2 h0) (abs_pos.2 h1)) (abs_pos.2 (sub_ne_zero.2 h01))
  obtain ⟨n, hn⟩ := exists_nat_gt (max (1 / d) (∑ i, |z i|))
  have hn1 : 1 / d < (n : ℝ) + 1 := by linarith [le_max_left (1 / d) (∑ i, |z i|)]
  have hle : 1 / ((n : ℝ) + 1) ≤ d := by
    rw [div_le_iff₀ (by positivity)]
    rw [div_lt_iff₀ hd0] at hn1
    linarith
  refine ⟨n, hle.trans ((min_le_left _ _).trans (min_le_left _ _)),
    hle.trans ((min_le_left _ _).trans (min_le_right _ _)), hle.trans (min_le_right _ _),
    fun i => ?_⟩
  rw [one_div_one_div]
  have := Finset.single_le_sum (f := fun j => |z j|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)
  have h3 := le_max_right (1 / d) (∑ i, |z i|)
  linarith

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {B A : Fin D → ℝ≥0 → Ω → ℝ}
  {α : ℝ} (h : IsBrownianFamily (Sum.elim B A) P)
include h

theorem evid_comb_ne_zero {ρ : ℝ} (hρ : ρ ^ 2 ≤ 1) {i₀ i₁ : Fin D} (hi : i₀ ≠ i₁) {σ : ℝ}
    (hσ : σ ^ 2 = 1) : ∀ᵐ ω ∂P, evid B A ρ 1 ω i₀ + σ * evid B A ρ 1 ω i₁ ≠ 0 := by
  set c : Comb (Fin D ⊕ Fin D) := [(ρ, Sum.inl i₀, 1), (√(1 - ρ ^ 2), Sum.inr i₀, 1),
    (σ * ρ, Sum.inl i₁, 1), (σ * √(1 - ρ ^ 2), Sum.inr i₁, 1)] with hcd
  have h1 := h.hasLaw_lin c
  have hc : covC c c = 2 := by
    have := Real.sq_sqrt (show 0 ≤ 1 - ρ ^ 2 by linarith)
    simp only [hcd, covC, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ite_true,
      reduceCtorEq, ite_false, min_self, NNReal.coe_one, Sum.inl.injEq, Sum.inr.injEq, hi, hi.symm]
    linear_combination (1 + σ ^ 2) * this + hσ
  rw [hc] at h1
  have h2 : (gaussianReal 0 (2 : ℝ).toNNReal) {0} = 0 := by
    have : NullSingletonClass (gaussianReal 0 (2 : ℝ).toNNReal) :=
      nullSingletonClass_gaussianReal (by simp)
    exact measure_singleton 0
  rw [← h1.map_eq, Measure.map_apply (h.measurable_lin _) (measurableSet_singleton 0)] at h2
  rw [ae_iff]
  refine measure_mono_null (fun ω hω => ?_) h2
  simp only [ne_eq, not_not, Set.mem_ofPred_eq] at hω
  simp only [Set.mem_preimage, Set.mem_singleton_iff]
  rw [← hω]
  simp only [hcd, lin, evid, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Sum.elim_inl,
    Sum.elim_inr]
  ring

theorem exists_generic (hα : α < 1) {ρ : ℝ} (hρ : ρ ^ 2 ≤ 1) {i₀ i₁ : Fin D} (hi : i₀ ≠ i₁)
    {F : Ω → ℝ} (hF : IsBrownianPayoff P B A α F) (hbin : ∀ᵐ ω ∂P, F ω = 0 ∨ F ω = 1) :
    ∃ τ : ℝ, 0 < τ ∧ τ ≤ 1 ∧ P {ω | F ω = 0 ∧ evid B A ρ 1 ω ∈ Gen i₀ i₁ τ} ≠ 0 := by
  have : IsProbabilityMeasure P := h.independent.isProbabilityMeasure
  by_contra hcon
  push Not at hcon
  have h1 : ∀ n : ℕ, P {ω | F ω = 0 ∧ evid B A ρ 1 ω ∈ Gen i₀ i₁ (1 / ((n : ℝ) + 1))} = 0 :=
    fun n => hcon _ (by positivity) (by
      rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n])
  have h2 := measure_iUnion_null h1
  have h3 : ∀ᵐ ω ∂P, F ω = 1 := by
    have h4 : ∀ᵐ ω ∂P, ω ∉ ⋃ n : ℕ,
        {ω | F ω = 0 ∧ evid B A ρ 1 ω ∈ Gen i₀ i₁ (1 / ((n : ℝ) + 1))} := measure_eq_zero_iff_ae_notMem.1 h2
    filter_upwards [h4, hbin, evid_ne_zero h hρ i₀, evid_ne_zero h hρ i₁,
      evid_comb_ne_zero h hρ hi (σ := 1) (by norm_num),
      evid_comb_ne_zero h hρ hi (σ := -1) (by norm_num)] with ω k1 k2 k3 k4 k5 k6
    rcases k2 with k2 | k2
    · exfalso
      obtain ⟨n, hn⟩ := exists_mem_Gen k3 k4 (fun h7 => by
        rcases abs_eq_abs.1 h7 with h8 | h8
        · exact k6 (by rw [h8]; ring)
        · exact k5 (by rw [h8]; ring))
      exact k1 (Set.mem_iUnion.2 ⟨n, k2, hn⟩)
    · exact k2
  have h5 : ∫ ω, F ω ∂P = α := ((payoff_iff h).1 hF).2.2.1
  rw [integral_congr_ae h3] at h5
  simp at h5
  linarith

/-- The first localization: a late time and a set of positive probability. -/
theorem exists_late_set {ρ : ℝ} (hρ : ρ ^ 2 ≤ 1) {i₀ i₁ : Fin D} {F : Ω → ℝ}
    (hF : IsBrownianPayoff P B A α F) {τ : ℝ} (h0 : 0 < τ) (h1 : τ ≤ 1) {p : ℝ}
    (hp : 0 < p) (hpP : p = P.real {ω | F ω = 0 ∧ evid B A ρ 1 ω ∈ Gen i₀ i₁ τ}) {Λ : ℝ}
    (hΛ : ∀ s : ℝ≥0, s < 1 → ∃ cs : ℝ, 0 < cs ∧ (1 - (s : ℝ)) * Real.log (1 / cs) ≤ Λ ∧
      P.real {ω | |evid B A ρ s ω i₀| ≤ 1 / (τ / 2) ∧ cm P B A s F ω ≤ cs} ≤ p / 4)
    {ε : ℝ} (hε : 0 < ε) : ∃ s : ℝ≥0, s < 1 ∧ 1 - (s : ℝ) ≤ ε ∧ ∃ cs : ℝ, 0 < cs ∧
      (1 - (s : ℝ)) * Real.log (1 / cs) ≤ Λ ∧
      0 < P.real {ω | evid B A ρ s ω ∈ Gen i₀ i₁ (τ / 2) ∧ cs < cm P B A s F ω ∧
        cm P B A s F ω ≤ ε} := by
  have : IsProbabilityMeasure P := h.independent.isProbabilityMeasure
  obtain ⟨s₀, hs₀, hlate⟩ := cm_late h hF (ε * √(p / 4)) (by positivity)
  -- a time close to one
  set r := min (min ε (1 / 2)) (min (1 - (s₀ : ℝ)) (p / 4 / (D + 1) * (τ / 4) ^ 2)) with hr
  have hr0 : 0 < r := lt_min (lt_min hε (by norm_num)) (lt_min (one_sub_pos hs₀) (by positivity))
  have hr1 : r ≤ 1 / 2 := (min_le_left _ _).trans (min_le_right _ _)
  obtain ⟨s, hs⟩ : ∃ s : ℝ≥0, (s : ℝ) = 1 - r := ⟨⟨1 - r, by linarith⟩, rfl⟩
  have hs1 : s < 1 := by rw [← NNReal.coe_lt_coe, hs, NNReal.coe_one]; linarith
  have hss : s₀ ≤ s := by
    rw [← NNReal.coe_le_coe, hs]
    linarith [(min_le_right _ _).trans (min_le_left _ _) |>.trans_eq' hr]
  have e1 : 1 - (s : ℝ) = r := by rw [hs]; ring
  obtain ⟨cs, hcs, hcsΛ, hcsP⟩ := hΛ s hs1
  refine ⟨s, hs1, by rw [e1]; exact (min_le_left _ _).trans (min_le_left _ _), cs, hcs, hcsΛ, ?_⟩
  set T := {ω | evid B A ρ s ω ∈ Gen i₀ i₁ (τ / 2) ∧ cs < cm P B A s F ω ∧
        cm P B A s F ω ≤ ε} with hT
  set T1 := {ω | ε ≤ |F ω - cm P B A s F ω|} with hT1
  set T2 := fun i : Fin D => {ω | τ / 4 ≤ |evid B A ρ 1 ω i - evid B A ρ s ω i|} with hT2
  set T3 := {ω | |evid B A ρ s ω i₀| ≤ 1 / (τ / 2) ∧ cm P B A s F ω ≤ cs} with hT3
  have hsub : {ω | F ω = 0 ∧ evid B A ρ 1 ω ∈ Gen i₀ i₁ τ} ⊆ T ∪ (T1 ∪ (⋃ i, T2 i) ∪ T3) := by
    rintro ω ⟨k1, k2⟩
    by_contra hω
    simp only [Set.mem_union, Set.mem_iUnion, not_or, not_exists] at hω
    obtain ⟨n0, ⟨n1, n2⟩, n3⟩ := hω
    have g1 : evid B A ρ s ω ∈ Gen i₀ i₁ (τ / 2) := Gen_move h0 h1 k2 fun i => not_le.1 (n2 i)
    have g2 : cm P B A s F ω ≤ ε := by
      have : |F ω - cm P B A s F ω| < ε := not_le.1 n1
      rw [k1, zero_sub, abs_neg] at this
      exact (le_abs_self _).trans this.le
    exact n0 ⟨g1, not_le.1 fun g3 => n3 ⟨g1.2.2.2 i₀, g3⟩, g2⟩
  have m1 : P.real T1 ≤ p / 4 := by
    have h2 : MemLp (fun ω => F ω - cm P B A s F ω) 2 P := (hF.memLp h).sub (memLp_cm h hF s)
    refine (chebyshev h2 hε).trans ?_
    have h3 := hlate s hss hs1.le
    rw [div_le_iff₀ (by positivity)]
    have h4 := pow_le_pow_left₀ (nrm_nonneg _) h3.le 2
    rw [mul_pow, Real.sq_sqrt (by positivity)] at h4
    linarith
  have m2 : P.real (⋃ i, T2 i) ≤ p / 4 := by
    refine (measureReal_iUnion_fintype_le _).trans ?_
    have h3 : ∀ i ∈ (Finset.univ : Finset (Fin D)), P.real (T2 i) ≤ p / 4 / (D + 1) := fun i _ => by
      obtain ⟨n1, n2⟩ := nrm_evid_sub h hρ i hs1.le
      refine (chebyshev n1 (by positivity)).trans ?_
      rw [n2, Real.sq_sqrt (one_sub_nonneg hs1.le), e1, div_le_iff₀ (by positivity)]
      exact (min_le_right _ _).trans (min_le_right _ _)
    have h4 := Finset.sum_le_card_nsmul _ _ _ h3
    rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h4
    refine h4.trans ?_
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  have m3 := (measureReal_mono (μ := P) hsub).trans (measureReal_union_le _ _)
  have m4 := measureReal_union_le (μ := P) (T1 ∪ ⋃ i, T2 i) T3
  have m5 := measureReal_union_le (μ := P) T1 (⋃ i, T2 i)
  rw [← hpP] at m3
  linarith

/-- The second localization: the evidence and the conditional mean are nearly constant. -/
theorem exists_late_point {ρ : ℝ} {i₀ i₁ : Fin D} {F : Ω → ℝ} {τ ε cs : ℝ} (hε : 0 < ε)
    (hcs : 0 < cs) (s : ℝ≥0)
    (hP : 0 < P.real {ω | evid B A ρ s ω ∈ Gen i₀ i₁ τ ∧ cs < cm P B A s F ω ∧
        cm P B A s F ω ≤ ε}) : ∃ z ∈ Gen i₀ i₁ τ, ∃ c : ℝ, cs / 2 < c ∧ c ≤ ε ∧
      0 < P.real {ω | dist (evid B A ρ s ω) z ≤ ε ∧ c ≤ cm P B A s F ω ∧
        cm P B A s F ω ≤ 2 * c} := by
  have : IsProbabilityMeasure P := h.independent.isProbabilityMeasure
  set X : Ω → (Fin D → ℝ) × ℝ := fun ω => (evid B A ρ s ω, cm P B A s F ω) with hX
  have mX : Measurable X := (measurable_evid h ρ s).prodMk
    ((measurable_cm s F).mono (h.past_le s) le_rfl)
  set U : Set ((Fin D → ℝ) × ℝ) := Gen i₀ i₁ τ ×ˢ Set.Ioc cs ε with hU
  have mU : MeasurableSet U := (isClosed_Gen _ _ _).measurableSet.prod measurableSet_Ioc
  have h1 : P.map X U ≠ 0 := by
    rw [Measure.map_apply mX mU]
    intro h2
    have : P.real {ω | evid B A ρ s ω ∈ Gen i₀ i₁ τ ∧ cs < cm P B A s F ω ∧
        cm P B A s F ω ≤ ε} = 0 := by rw [measureReal_def]; exact (ENNReal.toReal_eq_zero_iff _).2 (Or.inl h2)
    exact hP.ne' this
  obtain ⟨⟨z, c₀⟩, ⟨hz, hc₀⟩, h3⟩ := exists_mem_forall_mem_nhdsWithin_pos_measure h1
  have hc0 : 0 < c₀ := hcs.trans hc₀.1
  refine ⟨z, hz, 3 / 4 * c₀, by linarith [hc₀.1], by linarith [hc₀.2], ?_⟩
  have h4 := h3 (Metric.closedBall z ε ×ˢ Set.Icc (3 / 4 * c₀) (2 * (3 / 4 * c₀)))
    (mem_nhdsWithin_of_mem_nhds (prod_mem_nhds (Metric.closedBall_mem_nhds z hε)
      (Icc_mem_nhds (by linarith) (by linarith))))
  rw [Measure.map_apply mX (Metric.isClosed_closedBall.measurableSet.prod measurableSet_Icc)] at h4
  exact ENNReal.toReal_pos h4.ne' (measure_ne_top _ _)

end MartingalePowerUnknownTickSizesSynthesis
