/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import MartingalePowerUnknownTickSizesSynthesis.Defs
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Topology.Order.IntermediateValue

/-!
# The standard normal distribution function

Basic facts on `Phi` and `PhiInv`: continuity, strict monotonicity, the inverse identity, symmetry,
and a bound on the mass of short intervals.
-/

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace MartingalePowerUnknownTickSizesSynthesis

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

/-- The standard normal law. -/
abbrev γ : Measure ℝ := gaussianReal 0 1

instance : NullSingletonClass γ := nullSingletonClass_gaussianReal (by simp)

theorem Phi_eq (x : ℝ) : Phi x = γ.real (Set.Iic x) := by rw [Phi, cdf_eq_real]

theorem Phi_mono : Monotone Phi := fun x y h => by
  rw [Phi_eq, Phi_eq]; exact measureReal_mono (Set.Iic_subset_Iic.2 h)

theorem real_Ioi (x : ℝ) : γ.real (Set.Ioi x) = 1 - Phi x := by
  rw [Phi_eq, ← Set.compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic]

theorem real_Ioc {x y : ℝ} (h : x ≤ y) : γ.real (Set.Ioc x y) = Phi y - Phi x := by
  rw [Phi_eq, Phi_eq, ← Set.Iic_sdiff_Iic, measureReal_sdiff (Set.Iic_subset_Iic.2 h) measurableSet_Iic]

theorem gaussianPDFReal_le (x : ℝ) : gaussianPDFReal 0 1 x ≤ 1 / 2 := by
  rw [gaussianPDFReal]
  have h1 : (2 : ℝ) ≤ √(2 * Real.pi * (1 : ℝ≥0)) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    have := Real.two_le_pi
    push_cast; nlinarith
  have h2 : Real.exp (-(x - 0) ^ 2 / (2 * (1 : ℝ≥0))) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have := sq_nonneg (x - 0)
    push_cast; linarith
  calc _ ≤ (√(2 * Real.pi * (1 : ℝ≥0)))⁻¹ * 1 := by gcongr
    _ ≤ (2 : ℝ)⁻¹ * 1 := by gcongr
    _ = 1 / 2 := by norm_num

/-- An interval of length `y - x` has standard normal mass at most half its length. -/
theorem real_Icc_le {x y : ℝ} (h : x ≤ y) : γ.real (Set.Icc x y) ≤ (y - x) / 2 := by
  have h1 : γ (Set.Icc x y) ≤ ENNReal.ofReal ((y - x) / 2) := by
    rw [gaussianReal_apply 0 (by simp)]
    calc ∫⁻ z in Set.Icc x y, gaussianPDF 0 1 z ≤ ∫⁻ _ in Set.Icc x y, ENNReal.ofReal (1 / 2) := by
          refine lintegral_mono fun z => ENNReal.ofReal_le_ofReal (gaussianPDFReal_le z)
      _ = ENNReal.ofReal ((y - x) / 2) := by
          rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Icc,
            ← ENNReal.ofReal_mul (by norm_num)]
          congr 1; ring
  exact ENNReal.toReal_le_of_le_ofReal (by linarith) h1

theorem Phi_sub_le {x y : ℝ} (h : x ≤ y) : Phi y - Phi x ≤ (y - x) / 2 := by
  rw [← real_Ioc h]
  exact (measureReal_mono Set.Ioc_subset_Icc_self).trans (real_Icc_le h)

theorem Phi_lipschitz (x y : ℝ) : |Phi x - Phi y| ≤ |x - y| := by
  rcases le_total x y with h | h
  · have h1 := Phi_sub_le h
    have h2 := Phi_mono h
    rw [abs_sub_comm, abs_of_nonneg (by linarith), abs_sub_comm, abs_of_nonneg (by linarith)]
    linarith
  · have h1 := Phi_sub_le h
    have h2 := Phi_mono h
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    linarith

theorem Phi_continuous : Continuous Phi := by
  refine (LipschitzWith.of_dist_le_mul (K := 1) fun x y => ?_).continuous
  simpa [Real.dist_eq] using Phi_lipschitz x y

theorem real_Ioo_pos {x y : ℝ} (h : x < y) : 0 < γ.real (Set.Ioo x y) := by
  refine lt_of_le_of_ne measureReal_nonneg fun h0 => ?_
  have h1 : γ (Set.Ioo x y) = 0 := by
    rwa [eq_comm, measureReal_eq_zero_iff] at h0
  have h2 := gaussianReal_absolutelyContinuous' 0 (v := 1) (by simp) h1
  rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at h2
  linarith

theorem Phi_strictMono : StrictMono Phi := fun x y h => by
  have h1 := real_Ioc h.le
  have h2 : γ.real (Set.Ioo x y) ≤ γ.real (Set.Ioc x y) := measureReal_mono Set.Ioo_subset_Ioc_self
  have := real_Ioo_pos h
  linarith

theorem Phi_tendsto_atTop : Tendsto Phi atTop (𝓝 1) := tendsto_cdf_atTop _
theorem Phi_tendsto_atBot : Tendsto Phi atBot (𝓝 0) := tendsto_cdf_atBot _

theorem Phi_pos (x : ℝ) : 0 < Phi x :=
  lt_of_le_of_lt (cdf_nonneg _ (x - 1)) (Phi_strictMono (by linarith))

theorem Phi_lt_one (x : ℝ) : Phi x < 1 :=
  lt_of_lt_of_le (Phi_strictMono (by linarith : x < x + 1)) (cdf_le_one _ _)

theorem Phi_PhiInv {p : ℝ} (h0 : 0 < p) (h1 : p < 1) : Phi (PhiInv p) = p := by
  obtain ⟨a, ha⟩ := (Phi_tendsto_atBot.eventually_lt_const h0).exists
  obtain ⟨b, hb⟩ := (Phi_tendsto_atTop.eventually_const_lt h1).exists
  have hab : a ≤ b := by
    by_contra h
    have := Phi_mono (not_le.1 h).le
    linarith
  obtain ⟨x, -, hx⟩ := intermediate_value_Icc hab Phi_continuous.continuousOn ⟨ha.le, hb.le⟩
  have : {y | p ≤ Phi y} = Set.Ici x := by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_Ici]
    rw [← hx]
    exact Phi_strictMono.le_iff_le
  rw [PhiInv, this, csInf_Ici, hx]

theorem PhiInv_Phi (x : ℝ) : PhiInv (Phi x) = x :=
  Phi_strictMono.injective (Phi_PhiInv (Phi_pos x) (Phi_lt_one x))

theorem PhiInv_monotoneOn : MonotoneOn PhiInv (Set.Ioo 0 1) := fun p hp q hq h => by
  rw [← Phi_strictMono.le_iff_le, Phi_PhiInv hp.1 hp.2, Phi_PhiInv hq.1 hq.2]
  exact h

theorem Phi_neg (x : ℝ) : Phi (-x) = 1 - Phi x := by
  have h : γ.map (fun y => -y) = γ := by
    have := gaussianReal_map_neg (μ := 0) (v := 1)
    simpa using this
  rw [← real_Ioi, Phi_eq]
  conv_rhs => rw [← h]
  rw [map_measureReal_apply (by fun_prop) measurableSet_Ioi]
  have : (fun y : ℝ => -y) ⁻¹' Set.Ioi x = Set.Iio (-x) := by
    ext y; simp
  rw [this]
  exact measureReal_congr Iio_ae_eq_Iic.symm

/-- For `0 < c < 1`, the cutoff that a standard normal variable exceeds with probability `c`. -/
def cut (c : ℝ) : ℝ := PhiInv (1 - c)

theorem real_Ioi_cut {c : ℝ} (h0 : 0 < c) (h1 : c < 1) : γ.real (Set.Ioi (cut c)) = c := by
  rw [real_Ioi, cut, Phi_PhiInv (by linarith) (by linarith)]; ring

theorem PhiInv_eq_neg_cut {c : ℝ} (h0 : 0 < c) (h1 : c < 1) : PhiInv c = -cut c := by
  apply Phi_strictMono.injective
  rw [Phi_neg, Phi_PhiInv h0 h1, cut, Phi_PhiInv (by linarith) (by linarith)]; ring

theorem cut_lt_iff {c : ℝ} (h0 : 0 < c) (h1 : c < 1) (x : ℝ) : x < cut c ↔ c < 1 - Phi x := by
  rw [← Phi_strictMono.lt_iff_lt, cut, Phi_PhiInv (by linarith) (by linarith)]
  constructor <;> intro h <;> linarith

/-- The cutoff, extended by `0` outside `(0, 1)`. -/
def cut' (c : ℝ) : ℝ := if c ∈ Set.Ioo (0 : ℝ) 1 then cut c else 0

theorem measurable_cut' : Measurable cut' := by
  refine measurable_of_Ioi fun x => ?_
  have : cut' ⁻¹' Set.Ioi x = (Set.Ioo (0 : ℝ) 1 ∩ Set.Iio (1 - Phi x)) ∪
      ((Set.Ioo (0 : ℝ) 1)ᶜ ∩ {_c | x < 0}) := by
    ext c
    by_cases hc : c ∈ Set.Ioo (0 : ℝ) 1
    · simp only [Set.mem_preimage, cut', hc, ite_true, Set.mem_Ioi, Set.mem_union, Set.mem_inter_iff,
        true_and, Set.mem_Iio, Set.mem_compl_iff, not_true, false_and, or_false]
      exact cut_lt_iff hc.1 hc.2 x
    · simp only [Set.mem_preimage, cut', hc, ite_false, Set.mem_Ioi, Set.mem_union, Set.mem_inter_iff,
        false_and, Set.mem_compl_iff, not_false_eq_true, true_and, false_or, Set.mem_ofPred_eq]
  rw [this]
  exact (measurableSet_Ioo.inter measurableSet_Iio).union
    (measurableSet_Ioo.compl.inter (MeasurableSet.const _))

end MartingalePowerUnknownTickSizesSynthesis
