/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module


public import MartingalePowerUnknownTickSizesSynthesis.Value

/-!
# The largest adaptation gap

Let `K` be a compact set of strengths and `0 ≤ α ≤ 1`. One payoff loses at most the largest gap at
every strength in `K`. If `K` is nonempty, the largest gap is attained by a probability on `K`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace MartingalePowerUnknownTickSizesSynthesis

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

/-- A finitely supported strength law. -/
def finLaw {K : Set ℝ} (p : K →₀ ℝ≥0) : Measure ℝ :=
  ∑ u ∈ p.support, ((p u : ℝ≥0) : ℝ≥0∞) • Measure.dirac (u : ℝ)

theorem integral_finLaw {K : Set ℝ} (p : K →₀ ℝ≥0) (f : ℝ → ℝ) :
    ∫ u, f u ∂(finLaw p) = p.sum fun u a => (a : ℝ) * f u := by
  rw [finLaw, integral_finsetSum_measure]
  · refine Finset.sum_congr rfl fun u _ => ?_
    rw [integral_smul_measure, integral_dirac]; rfl
  · intro u _
    exact (integrable_dirac (by simp)).smul_measure ENNReal.coe_ne_top

theorem isStrengthLaw_finLaw {K : Set ℝ} (hK : MeasurableSet K) (p : K →₀ ℝ≥0)
    (hp : (p.sum fun _ a => (a : ℝ)) = 1) : IsStrengthLaw K (finLaw p) := by
  constructor
  · constructor
    rw [finLaw, Measure.finsetSum_apply ]
    simp only [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofNNReal_finsetSum, ENNReal.coe_eq_one, ← NNReal.coe_inj, NNReal.coe_sum]
    exact hp
  · rw [finLaw, Measure.finsetSum_apply ]
    refine Finset.sum_eq_zero fun u _ => ?_
    rw [Measure.smul_apply, Measure.dirac_apply' _ hK.compl]; simp

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {D : ℕ} {B A : Fin D → ℝ≥0 → Ω → ℝ}
  {α : ℝ} {K : Set ℝ}

variable (h : IsBrownianFamily (Sum.elim B A) P) (hα : 0 ≤ α ∧ α ≤ 1) (hK : IsCompact K) (ρ : ℝ)
include h hα

theorem value_nonneg (π : Measure ℝ) [IsProbabilityMeasure π] {b : ℝ}
    (hb : ∀ᵐ u ∂π, amp D u ≤ b) : 0 ≤ brownianValue P B A ρ α π := by
  obtain ⟨⟨F, hF, h1⟩, -⟩ := value_spec h hα hb ρ
  rw [← h1]
  exact integral_nonneg_of_ae (hF.1.mono fun ω hω => mul_nonneg hω.1 (likMix_nonneg _ _))

include hK

theorem integrable_value {π : Measure ℝ} (hπ : IsStrengthLaw K π) :
    Integrable (fun u => brownianValue P B A ρ α (Measure.dirac u)) π := by
  have := hπ.1
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (continuous_value h hα ρ).continuousOn
  exact Integrable.of_bound (continuous_value h hα ρ).aestronglyMeasurable C
    ((ae_mem_of_strengthLaw hπ).mono hC)

theorem integrable_mean {π : Measure ℝ} (hπ : IsStrengthLaw K π) {F : Ω → ℝ}
    (hF : IsBrownianPayoff P B A α F) :
    Integrable (fun u => ∫ ω, F ω * lik u (evid B A ρ 1 ω) ∂P) π := by
  have := hπ.1
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (continuous_mean h hF ρ).continuousOn
  exact Integrable.of_bound (continuous_mean h hF ρ).aestronglyMeasurable C
    ((ae_mem_of_strengthLaw hπ).mono hC)

theorem mean_eq {π : Measure ℝ} (hπ : IsStrengthLaw K π) {F : Ω → ℝ}
    (hF : IsBrownianPayoff P B A α F) :
    weightedMean P B A ρ π F = ∫ u, ∫ ω, F ω * lik u (evid B A ρ 1 ω) ∂P ∂π := by
  have := hπ.1
  obtain ⟨b, -, hb⟩ := exists_amp_ae (D := D) hK
  exact weightedMean_eq_integral h (hb π hπ) ρ (hF.memLp h (p := 2)).aestronglyMeasurable hF.1

theorem bddAbove_gap : BddAbove (adaptationGap P B A ρ α '' {π | IsStrengthLaw K π}) := by
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (continuous_value h hα ρ).continuousOn
  obtain ⟨b, -, hb⟩ := exists_amp_ae (D := D) hK
  refine ⟨C, ?_⟩
  rintro x ⟨π, hπ, rfl⟩
  have := hπ.1
  have h1 : ∫ u, brownianValue P B A ρ α (Measure.dirac u) ∂π ≤ C := by
    have := integral_mono_ae (integrable_value h hα hK ρ hπ) (integrable_const C)
      ((ae_mem_of_strengthLaw hπ).mono fun u hu => (le_abs_self _).trans (hC u hu))
    simpa using this
  have h2 := value_nonneg h hα ρ π (hb π hπ)
  unfold adaptationGap; linarith

theorem gap_le_loss {π : Measure ℝ} (hπ : IsStrengthLaw K π) :
    adaptationGap P B A ρ α π ≤ brownianLoss P B A ρ α K :=
  le_csSup (bddAbove_gap h hα hK ρ) ⟨π, hπ, rfl⟩

theorem gap_dirac (u : ℝ) : adaptationGap P B A ρ α (Measure.dirac u) = 0 := by
  rw [adaptationGap, integral_dirac, sub_self]

theorem loss_nonneg (hne : K.Nonempty) : 0 ≤ brownianLoss P B A ρ α K := by
  obtain ⟨u, hu⟩ := hne
  rw [← gap_dirac h hα hK ρ u]
  exact gap_le_loss h hα hK ρ (isStrengthLaw_dirac hu hK.measurableSet)

/-- If one payoff loses at most `δ` at every strength, then every gap is at most `δ`. -/
theorem gap_le_of_payoff {π : Measure ℝ} (hπ : IsStrengthLaw K π) {δ : ℝ} {F : Ω → ℝ}
    (hF : IsBrownianPayoff P B A α F) (hδ : ∀ u ∈ K,
      brownianValue P B A ρ α (Measure.dirac u) - δ ≤ ∫ ω, F ω * lik u (evid B A ρ 1 ω) ∂P) :
    adaptationGap P B A ρ α π ≤ δ := by
  have := hπ.1
  obtain ⟨b, -, hb⟩ := exists_amp_ae (D := D) hK
  have h1 := (value_spec h hα (hb π hπ) ρ).2.1 F hF
  rw [mean_eq h hα hK ρ hπ hF] at h1
  have h2 := integral_mono_ae (f := fun u => brownianValue P B A ρ α (Measure.dirac u) - δ)
    ((integrable_value h hα hK ρ hπ).sub (integrable_const δ))
    (integrable_mean h hα hK ρ hπ hF) ((ae_mem_of_strengthLaw hπ).mono hδ)
  rw [integral_sub (integrable_value h hα hK ρ hπ) (integrable_const δ)] at h2
  simp only [integral_const, probReal_univ, one_smul] at h2
  unfold adaptationGap; linarith

/-- One payoff loses at most the largest gap at every strength in `K`. -/
theorem exists_loss_payoff : ∃ F, IsBrownianPayoff P B A α F ∧ ∀ u ∈ K,
    brownianValue P B A ρ α (Measure.dirac u) - brownianLoss P B A ρ α K ≤
      ∫ ω, F ω * lik u (evid B A ρ 1 ω) ∂P := by
  obtain ⟨b, -, hb⟩ := exists_amp_ae (D := D) hK
  obtain ⟨F, hF, h1⟩ := exists_payoff_avg h hα.1 hα.2 (U := K)
    (fun u ω => lik u (evid B A ρ 1 ω))
    (fun u => brownianValue P B A ρ α (Measure.dirac u) - brownianLoss P B A ρ α K)
    (fun u => memLp_lik h u ρ 1 ENNReal.ofNat_ne_top)
    (fun u => by
      have := aesm_likMix h (Measure.dirac (u : ℝ)) ρ
      simpa only [likMix_dirac] using this)
    (fun p q G hp hG => by
      have hπ := isStrengthLaw_finLaw hK.measurableSet p hp
      have := hπ.1
      have h1 := gap_le_loss h hα hK ρ hπ
      have h2 := (value_spec h hα (hb _ hπ) ρ).2.2.1 ⟨q, G, hG, rfl⟩
      have h3 : (p.sum fun u a => (a : ℝ) *
          (brownianValue P B A ρ α (Measure.dirac u) - brownianLoss P B A ρ α K)) =
          ∫ u, brownianValue P B A ρ α (Measure.dirac u) ∂(finLaw p) -
            brownianLoss P B A ρ α K := by
        rw [integral_finLaw]
        simp only [Finsupp.sum, mul_sub, Finset.sum_sub_distrib]
        rw [← Finset.sum_mul]
        rw [Finsupp.sum] at hp; rw [hp, one_mul]
      have h4 : ∀ ω, (p.sum fun u a => (a : ℝ) * lik u (evid B A ρ 1 ω)) =
          likMix (finLaw p) (evid B A ρ 1 ω) := fun ω =>
        (integral_finLaw p fun u => lik u (evid B A ρ 1 ω)).symm
      simp only [h4]
      rw [h3]; unfold adaptationGap at h1; unfold pp; linarith [mul_comm q α])
  exact ⟨F, hF, fun u hu => h1 ⟨u, hu⟩⟩

/-- For nonempty `K` the largest gap is attained. -/
theorem exists_max_gap (hne : K.Nonempty) : ∃ π, IsStrengthLaw K π ∧
    adaptationGap P B A ρ α π = brownianLoss P B A ρ α K := by
  obtain ⟨b, -, hb⟩ := exists_amp_ae (D := D) hK
  have hKm := hK.measurableSet
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  obtain ⟨u₀, hu₀⟩ := hne
  have hne' : (adaptationGap P B A ρ α '' {π | IsStrengthLaw K π}).Nonempty :=
    ⟨_, _, isStrengthLaw_dirac hu₀ hKm, rfl⟩
  obtain ⟨x, -, hx, hx2⟩ := exists_seq_tendsto_sSup hne' (bddAbove_gap h hα hK ρ)
  choose π hπ hgap using hx2
  have hemb : MeasurableEmbedding (Subtype.val : K → ℝ) := MeasurableEmbedding.subtype_coe hKm
  have hmap : ∀ n, ((π n).comap (Subtype.val : K → ℝ)).map Subtype.val = π n := fun n => by
    rw [hemb.map_comap, Subtype.range_coe]
    exact Measure.restrict_eq_self_of_ae_mem (ae_mem_of_strengthLaw (hπ n))
  have hprob : ∀ n, IsProbabilityMeasure ((π n).comap (Subtype.val : K → ℝ)) := fun n => by
    have := (hπ n).1
    constructor
    have h1 := congrArg (fun μ : Measure ℝ => μ Set.univ) (hmap n)
    simp only [Measure.map_apply measurable_subtype_coe MeasurableSet.univ, Set.preimage_univ,
      measure_univ] at h1
    exact h1
  let ν : ℕ → ProbabilityMeasure K := fun n => ⟨_, hprob n⟩
  let 𝒰 : Ultrafilter (ProbabilityMeasure K) := (hyperfilter ℕ).map ν
  obtain ⟨ν₀, -, hν₀⟩ := isCompact_univ.ultrafilter_le_nhds' 𝒰 Filter.univ_mem
  have hν : Tendsto ν (hyperfilter ℕ) (𝓝 ν₀) := hν₀
  set π₀ : Measure ℝ := (ν₀ : Measure K).map Subtype.val with hπ₀
  have hs : IsStrengthLaw K π₀ := by
    refine ⟨(Measure.isProbabilityMeasure_map_iff measurable_subtype_coe.aemeasurable).2 inferInstance, ?_⟩
    rw [hπ₀, Measure.map_apply measurable_subtype_coe hKm.compl]
    simp
  have := hs.1
  obtain ⟨⟨F, hF, hF1⟩, -⟩ := value_spec h hα (hb _ hs) ρ
  refine ⟨π₀, hs, le_antisymm (gap_le_loss h hα hK ρ hs) ?_⟩
  -- the loss of the payoff that is optimal for the limit
  set f : ℝ → ℝ := fun u => brownianValue P B A ρ α (Measure.dirac u) -
    ∫ ω, F ω * lik u (evid B A ρ 1 ω) ∂P with hf
  have hfc : Continuous f := (continuous_value h hα ρ).sub (continuous_mean h hF ρ)
  have hint : ∀ π', IsStrengthLaw K π' → ∫ u, f u ∂π' =
      ∫ u, brownianValue P B A ρ α (Measure.dirac u) ∂π' - weightedMean P B A ρ π' F := by
    intro π' hπ'
    rw [mean_eq h hα hK ρ hπ' hF]
    exact integral_sub (integrable_value h hα hK ρ hπ') (integrable_mean h hα hK ρ hπ' hF)
  let g : BoundedContinuousFunction K ℝ :=
    BoundedContinuousFunction.mkOfCompact ⟨fun u => f u, hfc.comp continuous_subtype_val⟩
  have h1 : Tendsto (fun n => ∫ u, g u ∂(ν n : Measure K)) (hyperfilter ℕ)
      (𝓝 (∫ u, g u ∂(ν₀ : Measure K))) :=
    (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hν) g
  have h2 : ∀ n, ∫ u, g u ∂(ν n : Measure K) = ∫ u, f u ∂(π n) := fun n => by
    conv_rhs => rw [← hmap n, hemb.integral_map]
    rfl
  have h3 : ∫ u, g u ∂(ν₀ : Measure K) = adaptationGap P B A ρ α π₀ := by
    rw [adaptationGap, ← hF1, ← hint π₀ hs, hπ₀, hemb.integral_map]; rfl
  have h4 : ∀ n, x n ≤ ∫ u, g u ∂(ν n : Measure K) := fun n => by
    have := (hπ n).1
    rw [h2, hint _ (hπ n), ← hgap n, adaptationGap]
    linarith [(value_spec h hα (hb _ (hπ n)) ρ).2.1 F hF]
  rw [h3] at h1
  exact le_of_tendsto_of_tendsto (hx.mono_left (Nat.hyperfilter_le_atTop)) h1
    (Eventually.of_forall h4)

theorem loss_subsingleton (hne : K.Nonempty) (hs : K.Subsingleton) :
    brownianLoss P B A ρ α K = 0 := by
  obtain ⟨π, hπ, h1⟩ := exists_max_gap h hα hK ρ hne
  obtain ⟨u, hu⟩ := hne
  have hKu : K = {u} := hs.eq_singleton_of_mem hu
  have := hπ.1
  have h2 : π = Measure.dirac u := by
    have h3 := ae_mem_of_strengthLaw hπ
    rw [hKu] at h3
    have h4 : (id : ℝ → ℝ) =ᵐ[π] fun _ => u := h3
    have h5 : π.map (id : ℝ → ℝ) = π.map fun _ => u := Measure.map_congr h4
    rw [Measure.map_id, Measure.map_const, measure_univ, one_smul] at h5
    exact h5
  rw [← h1, h2, gap_dirac h hα hK]

end MartingalePowerUnknownTickSizesSynthesis
