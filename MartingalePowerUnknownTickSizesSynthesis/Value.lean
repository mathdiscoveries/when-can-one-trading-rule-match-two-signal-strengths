/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module


public import MartingalePowerUnknownTickSizesSynthesis.Duality
public import Mathlib.MeasureTheory.Measure.Prokhorov

/-!
# The Brownian value

Attainment and continuity of the value. `Loss.lean` constructs the payoff that attains the smallest
worst loss and the strength law that attains the largest gap.
-/

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace MartingalePowerUnknownTickSizesSynthesis

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {D : ℕ} {B A : Fin D → ℝ≥0 → Ω → ℝ}
  {α : ℝ}

theorem exists_amp_ae {K : Set ℝ} (hK : IsCompact K) :
    ∃ b : ℝ, 0 ≤ b ∧ ∀ π, IsStrengthLaw K π → ∀ᵐ u ∂π, amp D u ≤ b := by
  obtain ⟨b, hb0, hb⟩ := exists_amp_bound (D := D) hK
  exact ⟨b, hb0, fun π hπ => (ae_mem_of_strengthLaw hπ).mono hb⟩

theorem isStrengthLaw_dirac {K : Set ℝ} {u : ℝ} (hu : u ∈ K) (hK : MeasurableSet K) :
    IsStrengthLaw K (Measure.dirac u) :=
  ⟨inferInstance, by rw [Measure.dirac_apply' _ hK.compl]; simp [hu]⟩

variable (h : IsBrownianFamily (Sum.elim B A) P)
include h

theorem aesm_likMix (π : Measure ℝ) [SFinite π] (ρ : ℝ) :
    AEStronglyMeasurable[past (Sum.elim B A) 1] (fun ω => likMix π (evid B A ρ 1 ω)) P :=
  ((measurable_likMix π).comp
    (measurable_past_evid (B := B) (A := A) (t := 1) (s := 1) ρ le_rfl)).stronglyMeasurable.aestronglyMeasurable

theorem value_spec {α : ℝ} (hα : 0 ≤ α ∧ α ≤ 1) {b : ℝ} {π : Measure ℝ} [IsProbabilityMeasure π]
    (hb : ∀ᵐ u ∂π, amp D u ≤ b) (ρ : ℝ) :
    (∃ F, IsBrownianPayoff P B A α F ∧ weightedMean P B A ρ π F = brownianValue P B A ρ α π) ∧
    (∀ F, IsBrownianPayoff P B A α F → weightedMean P B A ρ π F ≤ brownianValue P B A ρ α π) ∧
    IsGLB (dualSet P B A α fun ω => likMix π (evid B A ρ 1 ω)) (brownianValue P B A ρ α π) := by
  obtain ⟨F, hF, h1, h2⟩ := strong_duality h hα.1 hα.2
    (memLp_likMix h hb ρ 1 (p := 2) ENNReal.ofNat_ne_top) (aesm_likMix h π ρ)
  have h3 : IsGreatest (weightedMean P B A ρ π '' {F | IsBrownianPayoff P B A α F})
      (weightedMean P B A ρ π F) := by
    refine ⟨⟨F, hF, rfl⟩, ?_⟩
    rintro x ⟨F', hF', rfl⟩
    exact h2 F' hF'
  have h4 : brownianValue P B A ρ α π = weightedMean P B A ρ π F := h3.csSup_eq
  rw [h4]
  exact ⟨⟨F, hF, rfl⟩, h2, h1⟩

/-- Changing the weight changes the mean of a payoff by at most the mean change of the weight. -/
theorem integral_unit_sub_le {F ℓ ℓ' : Ω → ℝ} (hF : IsBrownianPayoff P B A α F)
    (hℓ : MemLp ℓ 2 P) (hℓ' : MemLp ℓ' 2 P) :
    |∫ ω, F ω * ℓ ω ∂P - ∫ ω, F ω * ℓ' ω ∂P| ≤ ∫ ω, |ℓ ω - ℓ' ω| ∂P := by
  have : IsProbabilityMeasure P := h.independent.isProbabilityMeasure
  have hF2 : MemLp F 2 P := hF.memLp h
  have hd : Integrable (fun ω => ℓ ω - ℓ' ω) P :=
    (hℓ.integrable (by norm_num)).sub (hℓ'.integrable (by norm_num))
  rw [← integral_sub (integrable_mul' hF2 hℓ) (integrable_mul' hF2 hℓ')]
  refine abs_integral_le_integral_abs.trans (integral_mono_ae
    ((integrable_mul' hF2 hℓ).sub (integrable_mul' hF2 hℓ')).abs hd.abs (hF.1.mono fun ω hω => ?_))
  show |F ω * ℓ ω - F ω * ℓ' ω| ≤ |ℓ ω - ℓ' ω|
  rw [← mul_sub, abs_mul, abs_of_nonneg hω.1]
  exact mul_le_of_le_one_left (abs_nonneg _) hω.2

theorem value_dirac_spec {α : ℝ} (hα : 0 ≤ α ∧ α ≤ 1) (ρ u : ℝ) :
    (∃ F, IsBrownianPayoff P B A α F ∧
      ∫ ω, F ω * lik u (evid B A ρ 1 ω) ∂P = brownianValue P B A ρ α (Measure.dirac u)) ∧
    ∀ F, IsBrownianPayoff P B A α F →
      ∫ ω, F ω * lik u (evid B A ρ 1 ω) ∂P ≤ brownianValue P B A ρ α (Measure.dirac u) := by
  have := value_spec h hα (b := amp D u) (π := Measure.dirac u)
    (by rw [ae_dirac_eq]; exact Filter.eventually_pure.2 (le_refl (amp D u))) ρ
  simp only [weightedMean_dirac h] at this
  exact ⟨this.1, this.2.1⟩

theorem value_sub_le {α : ℝ} (hα : 0 ≤ α ∧ α ≤ 1) (ρ u v : ℝ) :
    |brownianValue P B A ρ α (Measure.dirac u) - brownianValue P B A ρ α (Measure.dirac v)| ≤
      ∫ ω, |lik u (evid B A ρ 1 ω) - lik v (evid B A ρ 1 ω)| ∂P := by
  have key : ∀ u v : ℝ, brownianValue P B A ρ α (Measure.dirac u) -
      brownianValue P B A ρ α (Measure.dirac v) ≤
      ∫ ω, |lik u (evid B A ρ 1 ω) - lik v (evid B A ρ 1 ω)| ∂P := by
    intro u v
    obtain ⟨F, hF, h1⟩ := (value_dirac_spec h hα ρ u).1
    have h2 := (value_dirac_spec h hα ρ v).2 F hF
    have h3 := (abs_le.1 (integral_unit_sub_le h hF
      (memLp_lik h u ρ 1 (p := 2) ENNReal.ofNat_ne_top)
      (memLp_lik h v ρ 1 (p := 2) ENNReal.ofNat_ne_top))).2
    linarith
  refine abs_sub_le_iff.2 ⟨key u v, ?_⟩
  have := key v u
  simp_rw [abs_sub_comm (lik v _)] at this
  exact this

theorem continuous_value {α : ℝ} (hα : 0 ≤ α ∧ α ≤ 1) (ρ : ℝ) :
    Continuous fun u => brownianValue P B A ρ α (Measure.dirac u) := by
  rw [continuous_iff_continuousAt]
  intro u₀
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  exact squeeze_zero (fun _ => dist_nonneg)
    (fun u => (Real.dist_eq _ _).trans_le (value_sub_le h hα ρ u u₀)) (tendsto_lik_sub h ρ 1 u₀)

theorem continuous_mean {F : Ω → ℝ} (hF : IsBrownianPayoff P B A α F) (ρ : ℝ) :
    Continuous fun u => ∫ ω, F ω * lik u (evid B A ρ 1 ω) ∂P := by
  rw [continuous_iff_continuousAt]
  intro u₀
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  exact squeeze_zero (fun _ => dist_nonneg)
    (fun u => (Real.dist_eq _ _).trans_le (integral_unit_sub_le h hF
      (memLp_lik h u ρ 1 (p := 2) ENNReal.ofNat_ne_top)
      (memLp_lik h u₀ ρ 1 (p := 2) ENNReal.ofNat_ne_top))) (tendsto_lik_sub h ρ 1 u₀)

end MartingalePowerUnknownTickSizesSynthesis
