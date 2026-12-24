/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import MartingalePowerUnknownTickSizesSynthesis.Defs
public import MartingalePowerUnknownTickSizesSynthesis.Chaining
public import MartingalePowerUnknownTickSizesSynthesis.Isonormal
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Brownian families exist

Mathlib defines real Brownian motion but does not yet construct one. This file does so. An isonormal
map on `L²(ℝ)` applied to the indicators of `(0, t]` has the Brownian covariance `min s t`. The
dyadic chaining lemma gives a version with continuous paths on `[0, 1]`, and `(1 + t) β(t / (1 +
t))`, with `β` its bridge, is a Brownian motion on `[0, ∞)`. Independent copies on a product space
give a Brownian family of any finite size, on a probability space in any universe.
-/

@[expose] public section

noncomputable section

namespace MartingalePowerUnknownTickSizesSynthesis

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal RealInnerProductSpace

/-- The indicator of `(0, t]` in `L²(ℝ)`. -/
def indIoc (t : ℝ) : Lp ℝ 2 (volume : Measure ℝ) :=
  indicatorConstLp 2 (measurableSet_Ioc (a := (0 : ℝ)) (b := t)) measure_Ioc_lt_top.ne (1 : ℝ)

theorem inner_indIoc {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) : ⟪indIoc s, indIoc t⟫ = s := by
  unfold indIoc
  rw [L2.real_inner_indicatorConstLp_one_indicatorConstLp_one measurableSet_Ioc measurableSet_Ioc
      measure_Ioc_lt_top.ne measure_Ioc_lt_top.ne,
    Set.inter_eq_left.2 (Set.Ioc_subset_Ioc_right hst)]
  simp [hs]

theorem norm_indIoc_sub_sq {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    ‖indIoc t - indIoc s‖ ^ 2 = t - s := by
  rw [norm_sub_sq_real, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    inner_indIoc (hs.trans hst) le_rfl, inner_indIoc hs le_rfl, real_inner_comm,
    inner_indIoc hs hst]
  ring

theorem indIoc_zero : indIoc 0 = 0 := by
  rw [← inner_self_eq_zero (𝕜 := ℝ), inner_indIoc le_rfl le_rfl]

/-- The fourth moment of a centred Gaussian law is a constant times the squared variance. -/
theorem exists_fourth_moment : ∃ C : ℝ, 0 ≤ C ∧ ∀ σ : ℝ,
    ∫⁻ x, ENNReal.ofReal (x ^ 4) ∂gaussianReal 0 (‖σ‖₊ ^ 2) = ENNReal.ofReal (C * (σ ^ 2) ^ 2) := by
  set c := ∫⁻ x, ENNReal.ofReal (x ^ 4) ∂gaussianReal 0 1 with hc
  have hfin : c ≠ ∞ := by
    have h := (memLp_id_gaussianReal (μ := 0) (v := 1) 4).integrable_norm_pow (by norm_num)
    have h2 : Integrable (fun x : ℝ => x ^ 4) (gaussianReal 0 1) := by
      refine h.congr (Eventually.of_forall fun x => ?_)
      simp [Even.pow_abs (n := 4) ⟨2, rfl⟩]
    exact h2.lintegral_lt_top.ne
  refine ⟨c.toReal, ENNReal.toReal_nonneg, fun σ => ?_⟩
  have hm : (gaussianReal 0 1).map (σ * ·) = gaussianReal 0 (‖σ‖₊ ^ 2) := by
    rw [gaussianReal_map_const_mul, mul_zero, mul_one]
    congr 1
    ext
    simp
  have hmeas : Measurable fun x : ℝ => ENNReal.ofReal (x ^ 4) := by fun_prop
  rw [← hm, lintegral_map hmeas (measurable_const_mul σ)]
  have e : ∀ x : ℝ, ENNReal.ofReal ((σ * x) ^ 4) =
      ENNReal.ofReal ((σ ^ 2) ^ 2) * ENNReal.ofReal (x ^ 4) := fun x => by
    rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
  simp_rw [e]
  rw [lintegral_const_mul _ hmeas, ← hc, mul_comm c.toReal, ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_toReal hfin]

/-- The vector whose isonormal image is the Brownian motion at time `t`. -/
def bridgeVec (t : ℝ≥0) : Lp ℝ 2 (volume : Measure ℝ) :=
  (1 + t : ℝ) • (indIoc (t / (1 + t)) - (t / (1 + t) : ℝ) • indIoc 1)

theorem inner_bridgeVec {s t : ℝ≥0} (hst : s ≤ t) : ⟪bridgeVec s, bridgeVec t⟫ = (s : ℝ) := by
  have hs : (0 : ℝ) ≤ s := s.2
  have hst' : (s : ℝ) ≤ t := hst
  have ht : (0 : ℝ) ≤ t := t.2
  have h1 : (0 : ℝ) < 1 + s := by linarith
  have h2 : (0 : ℝ) < 1 + t := by linarith
  have u0 : (0 : ℝ) ≤ s / (1 + s) := by positivity
  have uv : (s : ℝ) / (1 + s) ≤ t / (1 + t) := by
    rw [div_le_div_iff₀ h1 h2]; nlinarith
  have v1 : (t : ℝ) / (1 + t) ≤ 1 := by rw [div_le_one h2]; linarith
  unfold bridgeVec
  rw [real_inner_smul_left, real_inner_smul_right, inner_sub_left, inner_sub_right, inner_sub_right,
    real_inner_smul_left, real_inner_smul_left, real_inner_smul_right, real_inner_smul_right,
    inner_indIoc u0 uv, inner_indIoc u0 (uv.trans v1), inner_indIoc zero_le_one le_rfl,
    real_inner_comm, inner_indIoc (u0.trans uv) v1]
  field_simp
  ring

/-- **A Brownian motion exists**, with measurable coordinates and continuous paths. -/
theorem exists_brownian : ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
    (_ : IsProbabilityMeasure P) (w : ℝ≥0 → Ω → ℝ), (∀ t, Measurable (w t)) ∧
      IsBrownianReal w P := by
  obtain ⟨Ω, _, P, _, J, hJ⟩ := exists_isonormal (Lp ℝ 2 (volume : Measure ℝ))
  obtain ⟨C, hC, hfour⟩ := exists_fourth_moment
  obtain ⟨y, hym, hyc, hy⟩ := exists_continuous_version (P := P) (fun t ω => J (indIoc t) ω)
    (fun t => (Lp.stronglyMeasurable _).measurable) C hC (fun s t hs hst _ => by
      have h1 : (fun ω => ENNReal.ofReal ((J (indIoc t) ω - J (indIoc s) ω) ^ 4)) =ᵐ[P]
          fun ω => ENNReal.ofReal (J (indIoc t - indIoc s) ω ^ 4) := by
        rw [map_sub]
        filter_upwards [Lp.coeFn_sub (J (indIoc t)) (J (indIoc s))] with ω h
        rw [h, Pi.sub_apply]
      rw [lintegral_congr_ae h1]
      have hl := hasLaw_J hJ (indIoc t - indIoc s)
      have hmeas : Measurable fun x : ℝ => ENNReal.ofReal (x ^ 4) := by fun_prop
      rw [← lintegral_map' (f := fun x : ℝ => ENNReal.ofReal (x ^ 4)) hmeas.aemeasurable
        hl.aemeasurable, hl.map_eq]
      have h2 := hfour ‖indIoc t - indIoc s‖
      rw [nnnorm_norm, norm_indIoc_sub_sq hs hst] at h2
      exact h2.le)
  have hy' : ∀ t, 0 ≤ t → t ≤ 1 → y t =ᵐ[P] J (indIoc t) := by
    intro t h0 h1
    have hz : J (indIoc 0) =ᵐ[P] 0 := by
      rw [indIoc_zero, map_zero]; exact Lp.coeFn_zero _ _ _
    filter_upwards [hy t h0 h1, hz] with ω h2 h3
    rw [h2, h3, Pi.zero_apply, sub_zero]
  let w : ℝ≥0 → Ω → ℝ := fun t ω => (1 + t) * (y (t / (1 + t)) ω - t / (1 + t) * y 1 ω)
  have hpos : ∀ t : ℝ≥0, (0 : ℝ) < 1 + t := fun t => by positivity
  have hw : ∀ t, J (bridgeVec t) =ᵐ[P] w t := by
    intro t
    have h0 : (0 : ℝ) ≤ t / (1 + t) := div_nonneg t.2 (hpos t).le
    have h1 : (t : ℝ) / (1 + t) ≤ 1 := by rw [div_le_one (hpos t)]; linarith
    unfold bridgeVec
    rw [map_smul, map_sub, map_smul]
    filter_upwards [hy' _ h0 h1, hy' 1 zero_le_one le_rfl,
      Lp.coeFn_smul (1 + t : ℝ) (J (indIoc (t / (1 + t))) - (t / (1 + t) : ℝ) • J (indIoc 1)),
      Lp.coeFn_sub (J (indIoc (t / (1 + t)))) ((t / (1 + t) : ℝ) • J (indIoc 1)),
      Lp.coeFn_smul (t / (1 + t) : ℝ) (J (indIoc 1))] with ω a1 a2 a3 a4 a5
    rw [a3, Pi.smul_apply, a4, Pi.sub_apply, a5, Pi.smul_apply, ← a1, ← a2]
    simp [w, smul_eq_mul]
  refine ⟨Ω, _, P, inferInstance, w, fun t => ?_, ?_, ?_⟩
  · exact ((hym _).sub ((hym _).const_mul _)).const_mul _
  · refine IsPreBrownianReal.congr ?_ hw
    refine IsGaussianProcess.isPreBrownianReal_of_covariance (isGaussianProcess_J hJ bridgeVec)
      (fun t => integral_J hJ _) (fun s t hst => ?_)
    rw [← inner_bridgeVec hst]
    exact covariance_J hJ _ _
  · refine Eventually.of_forall fun ω => ?_
    have h1 : Continuous fun t : ℝ≥0 => (t : ℝ) / (1 + t) :=
      NNReal.continuous_coe.div (by fun_prop) fun t => (hpos t).ne'
    exact (by fun_prop : Continuous fun t : ℝ≥0 => (1 + t : ℝ)).mul
      (((hyc ω).comp h1).sub (h1.mul continuous_const))

/-- **Brownian families of any finite size exist**, on a probability space in any universe. -/
theorem exists_brownianFamily.{u} (ι : Type) [Fintype ι] :
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (W : ι → ℝ≥0 → Ω → ℝ), IsBrownianFamily W P := by
  obtain ⟨Ω₀, _, P₀, _, w, hm, hw⟩ := exists_brownian
  have hmp : ∀ i : ULift.{u} ι, MeasurePreserving (fun ω : ULift.{u} ι → Ω₀ => ω i)
      (Measure.pi fun _ => P₀) P₀ := fun i => measurePreserving_eval (fun _ => P₀) i
  refine ⟨ULift.{u} ι → Ω₀, inferInstance, Measure.pi fun _ => P₀, inferInstance,
    fun i t ω => w t (ω (ULift.up i)), fun i t => (hm t).comp (measurable_pi_apply _),
    fun i => ⟨⟨fun I => ?_⟩, ?_⟩, ?_⟩
  · exact (hw.hasLaw I).comp (hmp (ULift.up i)).hasLaw
  · exact (hmp (ULift.up i)).quasiMeasurePreserving.ae hw.cont
  · exact (iIndepFun_pi (μ := fun _ : ULift.{u} ι => P₀) (X := fun _ ω₀ t => w t ω₀)
      fun _ => (Measurable.of_eval hm).aemeasurable).precomp ULift.up_injective

/-- Two independent standard `D`-dimensional Brownian motions exist. -/
theorem exists_brownianPair.{u} (D : ℕ) :
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (B : Fin D → ℝ≥0 → Ω → ℝ) (A : Fin D → ℝ≥0 → Ω → ℝ),
      IsBrownianFamily (Sum.elim B A) P := by
  obtain ⟨Ω, i1, P, i2, W, hW⟩ := exists_brownianFamily.{u} (Fin D ⊕ Fin D)
  exact ⟨Ω, i1, P, i2, W ∘ Sum.inl, W ∘ Sum.inr, by rwa [Sum.elim_comp_inl_inr]⟩

end MartingalePowerUnknownTickSizesSynthesis
