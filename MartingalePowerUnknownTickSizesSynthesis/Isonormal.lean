/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.LevyConvergence
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Probability.Moments.Covariance

/-!
# An isonormal Gaussian map

For every real Hilbert space `H` there is a probability space and a linear isometry `J` of `H` into
its `L²` space such that every `J h` is a centred Gaussian variable of variance `‖h‖²`. Any family
`t ↦ J (v t)` is then a Gaussian process with covariance `⟪v s, v t⟫`.
-/

@[expose] public section

noncomputable section

namespace MartingalePowerUnknownTickSizesSynthesis

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal RealInnerProductSpace

section CenteredGaussian

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Elements of `L²(P)` that are centred Gaussian, with variance equal to the squared norm. -/
def centredGaussian (P : Measure Ω) : Set (Lp ℝ 2 P) :=
  {g | P.map g = gaussianReal 0 (‖g‖₊ ^ 2)}

theorem isClosed_centredGaussian : IsClosed (centredGaussian P) := by
  refine IsSeqClosed.isClosed fun g g₀ hg hlim => ?_
  have hae : ∀ f : Lp ℝ 2 P, AEMeasurable f P := fun f => (Lp.aestronglyMeasurable f).aemeasurable
  have hdist := (tendstoInMeasure_of_tendsto_Lp hlim).tendstoInDistribution (fun n => hae (g n))
  have := (Measure.isProbabilityMeasure_map_iff (μ := P) (hae g₀)).2 inferInstance
  refine Measure.ext_of_charFun (funext fun t => ?_)
  have h1 := hdist.tendsto_charFun t
  have h2 : Tendsto (fun n => charFun (P.map (g n)) t) atTop
      (𝓝 (charFun (gaussianReal 0 (‖g₀‖₊ ^ 2)) t)) := by
    have : ∀ n, charFun (P.map (g n)) t = charFun (gaussianReal 0 (‖g n‖₊ ^ 2)) t := fun n => by
      rw [show P.map (g n) = _ from hg n]
    simp_rw [this, charFun_gaussianReal]
    have hn : Tendsto (fun n => ((‖g n‖₊ ^ 2 : ℝ≥0) : ℝ)) atTop (𝓝 ((‖g₀‖₊ ^ 2 : ℝ≥0) : ℝ)) := by
      push_cast
      exact (hlim.norm).pow 2
    have hc := (Complex.continuous_ofReal.tendsto _).comp hn
    refine (Complex.continuous_exp.tendsto _).comp ?_
    exact tendsto_const_nhds.sub ((hc.mul_const _).div_const _)
  exact tendsto_nhds_unique h1 h2

omit [IsProbabilityMeasure P] in
theorem integral_sq_eq_norm_sq (g : Lp ℝ 2 P) : ∫ ω, g ω ^ 2 ∂P = ‖g‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  simp [pow_two]

omit [IsProbabilityMeasure P] in
theorem mem_centredGaussian_of_hasGaussianLaw {g : Lp ℝ 2 P} (h : HasGaussianLaw g P)
    (h0 : ∫ ω, g ω ∂P = 0) : g ∈ centredGaussian P := by
  change P.map g = _
  rw [h.map_eq_gaussianReal, h0]
  congr 1
  rw [variance_of_integral_eq_zero h.aemeasurable h0]
  have := integral_sq_eq_norm_sq g
  rw [this]
  ext
  simp

end CenteredGaussian

section Isonormal

variable {κ : Type}

/-- The law of independent standard normal coordinates. -/
abbrev stdProduct (κ : Type) : Measure (κ → ℝ) := Measure.infinitePi fun _ => gaussianReal 0 1

theorem hasLaw_coord (i : κ) :
    HasLaw (fun ω : κ → ℝ => ω i) (gaussianReal 0 1) (stdProduct κ) :=
  (measurePreserving_eval_infinitePi (fun _ : κ => gaussianReal 0 1) i).hasLaw

theorem memLp_coord (i : κ) : MemLp (fun ω : κ → ℝ => ω i) 2 (stdProduct κ) :=
  (hasLaw_coord i).hasGaussianLaw.memLp_two

theorem iIndepFun_coord : iIndepFun (fun (i : κ) (ω : κ → ℝ) => ω i) (stdProduct κ) :=
  iIndepFun_infinitePi (P := fun _ : κ => gaussianReal 0 1) (X := fun _ x => x)
    (fun _ => measurable_id)

theorem integral_coord (i : κ) : ∫ ω : κ → ℝ, ω i ∂stdProduct κ = 0 := by
  rw [(hasLaw_coord i).integral_eq, integral_id_gaussianReal]

/-- A coordinate as an element of `L²`. -/
def coordLp (i : κ) : Lp ℝ 2 (stdProduct κ) := (memLp_coord i).toLp

theorem coordLp_ae (i : κ) : coordLp i =ᵐ[stdProduct κ] fun ω => ω i := (memLp_coord i).coeFn_toLp

theorem orthonormal_coordLp : Orthonormal ℝ (coordLp (κ := κ)) := by
  classical
  rw [orthonormal_iff_ite]
  intro i j
  have h : ⟪coordLp i, coordLp j⟫ = ∫ ω : κ → ℝ, ω i * ω j ∂stdProduct κ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [coordLp_ae i, coordLp_ae j] with ω h1 h2
    simp [h1, h2, mul_comm]
  rw [h]
  split_ifs with hij
  · subst hij
    have hv := (hasLaw_coord i).variance_eq
    rw [variance_id_gaussianReal, variance_of_integral_eq_zero (hasLaw_coord i).aemeasurable
      (integral_coord i)] at hv
    simpa [pow_two] using hv
  · have := (iIndepFun_coord.indepFun hij).integral_mul_eq_mul_integral
      (hasLaw_coord i).aemeasurable.aestronglyMeasurable
      (hasLaw_coord j).aemeasurable.aestronglyMeasurable
    rw [integral_coord, zero_mul] at this
    exact this

theorem finset_sum_mem (s : Finset κ) (c : κ → ℝ) :
    ∑ i ∈ s, c i • coordLp i ∈ centredGaussian (stdProduct κ) := by
  have hae : (∑ i ∈ s, c i • coordLp i : Lp ℝ 2 (stdProduct κ)) =ᵐ[stdProduct κ]
      fun ω => ∑ i : s, c i * ω i := by
    have h1 : ∀ i ∈ s, (c i • coordLp i : Lp ℝ 2 (stdProduct κ)) =ᵐ[stdProduct κ]
        fun ω => c i * ω i := fun i _ => by
      filter_upwards [Lp.coeFn_smul (c i) (coordLp i), coordLp_ae i] with ω h1 h2
      simp [h1, h2]
    have h2 := (Finset.eventually_all s).2 h1
    filter_upwards [Lp.coeFn_finsetSum s fun i => c i • coordLp i, h2] with ω h3 h4
    rw [h3, Finset.sum_apply, Finset.sum_congr rfl h4, ← Finset.sum_coe_sort]
  have hg : HasGaussianLaw (fun ω : κ → ℝ => ∑ i : s, c i * ω i) (stdProduct κ) := by
    refine iIndepFun.hasGaussianLaw_fun_sum (fun i : s =>
      (hasLaw_coord (i : κ)).hasGaussianLaw.fun_smul (c i)) ?_
    exact (iIndepFun_coord.precomp Subtype.val_injective).comp (fun (i : s) x => c i * x)
      (fun i => measurable_const_mul (c i))
  refine mem_centredGaussian_of_hasGaussianLaw (hg.congr hae.symm) ?_
  rw [integral_congr_ae hae, integral_finsetSum (f := fun (i : s) (ω : κ → ℝ) => c i * ω i) _
    fun i _ => ((memLp_coord (i : κ)).integrable one_le_two).const_mul _]
  simp_rw [integral_const_mul, integral_coord, mul_zero, Finset.sum_const_zero]

/-- **Existence of an isonormal Gaussian map** on a real Hilbert space. -/
theorem exists_isonormal (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (J : H →ₗᵢ[ℝ] Lp ℝ 2 P), ∀ h, J h ∈ centredGaussian P := by
  obtain ⟨w, b, -⟩ := exists_hilbertBasis ℝ H
  let hV := (orthonormal_coordLp (κ := w)).orthogonalFamily
  refine ⟨w → ℝ, inferInstance, stdProduct w, inferInstance,
    hV.linearIsometry.comp b.repr.toLinearIsometry, fun h => ?_⟩
  have hs := hV.hasSum_linearIsometry (b.repr h)
  refine isClosed_centredGaussian.mem_of_tendsto hs (Eventually.of_forall fun s => ?_)
  simpa using finset_sum_mem s (fun i => b.repr h i)

end Isonormal

section Process

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {J : H →ₗᵢ[ℝ] Lp ℝ 2 P}

omit [IsProbabilityMeasure P] in
theorem aemeasurable_J (h : H) : AEMeasurable (J h) P := (Lp.aestronglyMeasurable _).aemeasurable

omit [IsProbabilityMeasure P] in
theorem hasLaw_J (hJ : ∀ h, J h ∈ centredGaussian P) (h : H) :
    HasLaw (J h) (gaussianReal 0 (‖h‖₊ ^ 2)) P := by
  refine ⟨aemeasurable_J h, ?_⟩
  have := hJ h
  change P.map (J h) = _ at this
  rw [this]
  congr 2
  exact NNReal.eq (J.norm_map h)

omit [IsProbabilityMeasure P] in
theorem integral_J (hJ : ∀ h, J h ∈ centredGaussian P) (h : H) : ∫ ω, J h ω ∂P = 0 := by
  rw [(hasLaw_J hJ h).integral_eq, integral_id_gaussianReal]

theorem covariance_J (hJ : ∀ h, J h ∈ centredGaussian P) (a b : H) :
    cov[J a, J b; P] = ⟪a, b⟫ := by
  rw [covariance_eq_sub (Lp.memLp _) (Lp.memLp _), integral_J hJ, integral_J hJ, mul_zero, sub_zero,
    ← J.inner_map_map, L2.inner_def]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  simp [mul_comm]

omit [IsProbabilityMeasure P] in
theorem isGaussianProcess_J (hJ : ∀ h, J h ∈ centredGaussian P) {T : Type*} (v : T → H) :
    IsGaussianProcess (fun t ω => J (v t) ω) P where
  hasGaussianLaw I := by
    classical
    have hm : AEMeasurable (fun ω => I.restrict fun t => J (v t) ω) P :=
      AEMeasurable.of_eval fun i => aemeasurable_J _
    refine ⟨hm, isGaussian_of_isGaussian_map fun l => ?_⟩
    rw [AEMeasurable.map_map_of_aemeasurable (by fun_prop) hm]
    have hae : (l ∘ fun ω => I.restrict fun t => J (v t) ω) =ᵐ[P]
        J (∑ i : I, l (Pi.single i 1) • v i) := by
      rw [map_sum]
      have h2 := (ae_all_iff (μ := P)).2 fun i : I =>
        Lp.coeFn_smul (l (Pi.single i 1)) (J (v i))
      filter_upwards [Lp.coeFn_finsetSum Finset.univ fun i : I =>
        J (l (Pi.single i 1) • v i), h2] with ω h3 h4
      rw [h3, Finset.sum_apply, Function.comp_apply]
      conv_lhs => rw [← Finset.univ_sum_single (I.restrict fun t => J (v t) ω), map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, h4 i, Pi.smul_apply, smul_eq_mul, mul_comm,
        ← smul_eq_mul (a := J (v i) ω), ← map_smul]
      congr 1
      ext j
      by_cases hj : j = i
      · subst hj; simp
      · simp [hj]
    rw [Measure.map_congr hae, (hasLaw_J hJ _).map_eq]
    infer_instance

end Process

end MartingalePowerUnknownTickSizesSynthesis
