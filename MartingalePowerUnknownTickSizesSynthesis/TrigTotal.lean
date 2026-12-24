/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import MartingalePowerUnknownTickSizesSynthesis.MeanSquare
public import Mathlib.MeasureTheory.Constructions.Projective
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Unique
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.MeasureTheory.Measure.WithDensityFinite

/-!
# Trigonometric functions of the past are total

An integrable function determined by the past up to time `s` vanishes as soon as it is orthogonal to
the cosine of every finite linear combination of past values, with every phase.
-/

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace MartingalePowerUnknownTickSizesSynthesis

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {ι : Type*} {W : ι → ℝ≥0 → Ω → ℝ}

theorem past_eq_comap (W : ι → ℝ≥0 → Ω → ℝ) (s : ℝ≥0) : past W s =
    MeasurableSpace.comap (fun ω (p : ι × Set.Iic s) => W p.1 p.2 ω) MeasurableSpace.pi := by
  apply le_antisymm
  · refine iSup_le fun i => iSup_le fun r => ?_
    have : W i r = (fun x : ι × Set.Iic s → ℝ => x (i, r)) ∘
      (fun ω (p : ι × Set.Iic s) => W p.1 p.2 ω) := rfl
    rw [this, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_pi_apply (i, r)).comap_le
  · rw [← measurable_iff_comap_le]
    exact @Measurable.of_eval _ _ _ (past W s) _ _ fun p => measurable_past p.1 p.2.2

theorem exists_comb_of_dual {s : ℝ≥0} (I : Finset (ι × Set.Iic s)) (L : StrongDual ℝ (I → ℝ)) :
    ∃ c : Comb ι, (∀ x ∈ c, x.2.2 ≤ s) ∧
      ∀ ω : Ω, L (I.restrict fun p => W p.1 p.2 ω) = lin W c ω := by
  classical
  refine ⟨Finset.univ.toList.map fun p : I => (L (Pi.single p 1), p.1.1, p.1.2.1), ?_, fun ω => ?_⟩
  · intro x hx
    simp only [List.mem_map] at hx
    obtain ⟨p, -, rfl⟩ := hx
    exact p.1.2.2
  · have h1 := LinearMap.pi_apply_eq_sum_univ L.toLinearMap (I.restrict fun p => W p.1 p.2 ω)
    have h2 : L (I.restrict fun p => W p.1 p.2 ω) = _ := h1
    rw [h2, lin, List.map_map, Finset.sum_map_toList]
    refine Finset.sum_congr rfl fun p _ => ?_
    have : (fun j : I => if p = j then (1 : ℝ) else 0) = Pi.single p 1 := by
      ext j; simp [Pi.single_apply, eq_comm]
    simp only [Function.comp_apply, Finset.restrict_def, smul_eq_mul, ContinuousLinearMap.coe_coe]
    rw [mul_comm, ← this]

theorem integral_withDensity_ofReal {X : Ω → ℝ} (hX : Integrable X P) (f : Ω → ℂ) :
    ∫ ω, f ω ∂(P.withDensity fun ω => ENNReal.ofReal (X ω)) = ∫ ω, max (X ω) 0 • f ω ∂P := by
  rw [integral_withDensity_eq_integral_toReal_smul₀ hX.aemeasurable.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp [ENNReal.toReal_ofReal']

theorem trig_total [IsFiniteMeasure P] (hW : ∀ i t, Measurable (W i t)) {s : ℝ≥0} {X : Ω → ℝ}
    (hX : Integrable X P) (hm : AEStronglyMeasurable[past W s] X P)
    (ho : ∀ c : Comb ι, (∀ x ∈ c, x.2.2 ≤ s) → ∀ φ : ℝ,
      ∫ ω, X ω * Real.cos (φ + lin W c ω) ∂P = 0) : X =ᵐ[P] 0 := by
  have hle : past W s ≤ mΩ := iSup_le fun i => iSup_le fun r => (hW i r).comap_le
  set Y : Ω → (ι × Set.Iic s → ℝ) := fun ω p => W p.1 p.2 ω with hY
  have hYm : Measurable Y := Measurable.of_eval fun p => hW p.1 p.2
  have f1 : IsFiniteMeasure (P.withDensity fun ω => ENNReal.ofReal (X ω)) :=
    isFiniteMeasure_withDensity_ofReal hX.2
  have f2 : IsFiniteMeasure (P.withDensity fun ω => ENNReal.ofReal (-X ω)) :=
    isFiniteMeasure_withDensity_ofReal hX.neg.2
  have key : (P.withDensity fun ω => ENNReal.ofReal (X ω)).map Y =
      (P.withDensity fun ω => ENNReal.ofReal (-X ω)).map Y := by
    refine IsProjectiveLimit.unique (P := fun I =>
      ((P.withDensity fun ω => ENNReal.ofReal (X ω)).map Y).map I.restrict) (fun I => rfl)
      fun I => ?_
    refine Measure.ext_of_charFunDual (funext fun L => ?_)
    obtain ⟨c, hc, hcL⟩ := exists_comb_of_dual (W := W) I L
    have hr : Measurable (I.restrict (π := fun _ => ℝ)) := by fun_prop
    have hcont : ∀ ν : Measure (I → ℝ), AEStronglyMeasurable
        (fun x => Complex.exp (L x * Complex.I)) ν := fun ν => by
      refine Continuous.aestronglyMeasurable ?_
      fun_prop
    have hcm : Measurable (lin W c) := by
      have : lin W c = fun ω => L (I.restrict (Y ω)) := funext fun ω => (hcL ω).symm
      rw [this]; exact L.continuous.measurable.comp (hr.comp hYm)
    rw [charFunDual_apply, charFunDual_apply, integral_map hr.aemeasurable (hcont _),
      integral_map hr.aemeasurable (hcont _), integral_map hYm.aemeasurable,
      integral_map hYm.aemeasurable, integral_withDensity_ofReal hX,
      integral_withDensity_ofReal (X := fun ω => -X ω) hX.neg, eq_comm, ← sub_eq_zero]
    rotate_left
    · exact ((L.continuous.measurable.comp hr).complex_ofReal.mul_const _).cexp.aestronglyMeasurable
    · exact ((L.continuous.measurable.comp hr).complex_ofReal.mul_const _).cexp.aestronglyMeasurable
    simp only [hcL, hY]
    have hb : ∀ g : Ω → ℝ, Integrable g P →
        Integrable (fun ω => g ω • Complex.exp ((lin W c ω : ℂ) * Complex.I)) P := by
      intro g hg
      refine Integrable.mono hg (hg.aestronglyMeasurable.smul
        ((hcm.complex_ofReal.mul_const _).cexp).aestronglyMeasurable)
        (Eventually.of_forall fun ω => ?_)
      rw [norm_smul, Complex.norm_exp_ofReal_mul_I, mul_one]
    rw [← integral_sub (hb (fun ω => max (X ω) 0) hX.pos_part)
      (hb (fun ω => max (-X ω) 0) hX.neg.pos_part)]
    have e : ∀ ω, max (X ω) 0 • Complex.exp ((lin W c ω : ℂ) * Complex.I) -
        max (-X ω) 0 • Complex.exp ((lin W c ω : ℂ) * Complex.I) =
        ((X ω * Real.cos (0 + lin W c ω) : ℝ) : ℂ) +
          ((X ω * Real.cos (-(Real.pi / 2) + lin W c ω) : ℝ) : ℂ) * Complex.I := by
      intro ω
      have h1 : max (X ω) 0 - max (-X ω) 0 = X ω := by
        rcases le_total 0 (X ω) with h | h
        · rw [max_eq_left h, max_eq_right (by linarith)]; ring
        · rw [max_eq_right h, max_eq_left (by linarith)]; ring
      rw [← sub_smul, h1, Complex.exp_mul_I, zero_add,
        show -(Real.pi / 2) + lin W c ω = lin W c ω - Real.pi / 2 by ring, Real.cos_sub_pi_div_two]
      rw [Complex.real_smul]
      push_cast; ring
    simp_rw [e]
    have i1 : ∀ φ : ℝ, Integrable (fun ω => X ω * Real.cos (φ + lin W c ω)) P := fun φ => by
      refine Integrable.mono hX (hX.aestronglyMeasurable.mul
        (Real.measurable_cos.comp (hcm.const_add φ)).aestronglyMeasurable)
        (Eventually.of_forall fun ω => ?_)
      rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (Real.abs_cos_le_one _)
    rw [integral_add (i1 _).ofReal ((i1 _).ofReal.mul_const _), integral_mul_const,
      integral_complex_ofReal, integral_complex_ofReal, ho c hc, ho c hc]
    simp
  refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite' hle (fun E _ _ => hX.integrableOn)
    (fun E _ _ => (integrable_zero _ _ _).integrableOn) (fun E hE _ => ?_) hm
    aestronglyMeasurable_zero
  simp only [Pi.zero_apply, integral_zero]
  rw [past_eq_comap] at hE
  obtain ⟨T, hT, rfl⟩ := hE
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hX.integrableOn, sub_eq_zero]
  congr 1
  have h1 := congrArg (fun ν => ν T) key
  simp only [Measure.map_apply hYm hT, withDensity_apply _ (hYm hT)] at h1
  exact h1

end MartingalePowerUnknownTickSizesSynthesis
