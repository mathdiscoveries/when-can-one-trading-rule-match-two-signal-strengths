/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import MartingalePowerUnknownTickSizesSynthesis.MeanSquare
public import MartingalePowerUnknownTickSizesSynthesis.Normal

/-!
# Independence and moments for combinations of Brownian values

Uncorrelated families of combinations generate independent σ-algebras, functions of independent
pieces multiply under the mean, and functions of one combination are standard normal integrals.
-/

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace MartingalePowerUnknownTickSizesSynthesis

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {ι : Type*} {W : ι → ℝ≥0 → Ω → ℝ}

theorem comap_pi_eq {S : Type*} (X : S → Ω → ℝ) :
    MeasurableSpace.comap (fun ω s => X s ω) MeasurableSpace.pi =
      ⨆ s, MeasurableSpace.comap (X s) inferInstance := by
  rw [MeasurableSpace.pi, MeasurableSpace.comap_iSup]
  simp_rw [MeasurableSpace.comap_comp]
  rfl

theorem integral_mul_of_indep {m₁ m₂ : MeasurableSpace Ω} (h : Indep m₁ m₂ P) (h₁ : m₁ ≤ mΩ)
    (h₂ : m₂ ≤ mΩ) {f g : Ω → ℝ} (hf : Measurable[m₁] f) (hg : Measurable[m₂] g) :
    ∫ ω, f ω * g ω ∂P = (∫ ω, f ω ∂P) * ∫ ω, g ω ∂P := by
  have h3 : IndepFun f g P :=
    indep_of_indep_of_le_left (indep_of_indep_of_le_right h hg.comap_le) hf.comap_le
  exact h3.integral_fun_mul_eq_mul_integral (hf.mono h₁ le_rfl).aestronglyMeasurable
    (hg.mono h₂ le_rfl).aestronglyMeasurable

section Cov

variable [DecidableEq ι]

theorem covC_append_right (c d e : Comb ι) : covC c (d ++ e) = covC c d + covC c e := by
  induction c with
  | nil => simp [covC]
  | cons x c ih =>
    simp only [covC, List.map_cons, List.sum_cons, List.map_append, List.sum_append] at ih ⊢
    rw [ih]; ring

theorem covC_append_left (c d e : Comb ι) : covC (c ++ d) e = covC c e + covC d e := by
  simp [covC]

theorem covC_comm (c d : Comb ι) : covC c d = covC d c := by
  induction c with
  | nil =>
    induction d with
    | nil => rfl
    | cons y d ih => simp [covC] at ih ⊢
  | cons x c ih =>
    have h1 : covC (x :: c) d = covC [x] d + covC c d := covC_append_left [x] c d
    have h2 : covC d (x :: c) = covC d [x] + covC d c := covC_append_right d [x] c
    rw [h1, h2, ih]
    congr 1
    simp only [covC, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    congr 1
    refine List.map_congr_left fun y _ => ?_
    by_cases h : x.2.1 = y.2.1
    · simp [h, min_comm, mul_comm]
    · simp [h, Ne.symm h]

/-- The combination `a (W i t - W i s)`. -/
def sinc (a : ℝ) (i : ι) (s t : ℝ≥0) : Comb ι := [(a, i, t), (-a, i, s)]

theorem lin_sinc (a : ℝ) (i : ι) (s t : ℝ≥0) (ω : Ω) :
    lin W (sinc a i s t) ω = a * (W i t ω - W i s ω) := by simp [sinc]; ring

theorem covC_sinc_eq_zero (c : Comb ι) (a : ℝ) (i : ι) (s t : ℝ≥0)
    (h : ∀ x ∈ c, x.2.1 = i → min x.2.2 t = min x.2.2 s) : covC c (sinc a i s t) = 0 := by
  induction c with
  | nil => simp [covC]
  | cons x c ih =>
    have h1 : covC (x :: c) (sinc a i s t) = covC [x] (sinc a i s t) + covC c (sinc a i s t) :=
      covC_append_left [x] c _
    rw [h1, ih fun y hy => h y (by simp [hy]), add_zero]
    by_cases hx : x.2.1 = i
    · have h2 := congrArg (fun r : ℝ≥0 => (r : ℝ)) (h x (by simp) hx)
      simp only [covC, sinc, hx, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        ite_true] at h2 ⊢
      rw [h2]; ring
    · simp [covC, sinc, hx]

/-- The increment of a combination when its times are truncated at `u` and at `u'`. -/
def incrL (c : Comb ι) (u u' : ℝ≥0) : Comb ι :=
  c.flatMap fun x => sinc x.1 x.2.1 (min x.2.2 u) (min x.2.2 u')

/-- A combination with its times truncated at `u`. -/
def truncL (c : Comb ι) (u : ℝ≥0) : Comb ι := c.map fun x => (x.1, x.2.1, min x.2.2 u)

theorem lin_incrL (c : Comb ι) (u u' : ℝ≥0) (ω : Ω) :
    lin W (incrL c u u') ω = lin W (truncL c u') ω - lin W (truncL c u) ω := by
  induction c with
  | nil => simp [incrL, truncL]
  | cons x c ih =>
    have h1 : incrL (x :: c) u u' = sinc x.1 x.2.1 (min x.2.2 u) (min x.2.2 u') ++ incrL c u u' := by
      simp [incrL]
    have h2 : ∀ v, truncL (x :: c) v = (x.1, x.2.1, min x.2.2 v) :: truncL c v := by
      simp [truncL]
    rw [h1, h2, h2, lin_append, lin_cons, lin_cons, ih, lin_sinc]; ring

theorem mem_truncL_le {c : Comb ι} {u : ℝ≥0} {x} (hx : x ∈ truncL c u) : x.2.2 ≤ u := by
  simp only [truncL, List.mem_map] at hx
  obtain ⟨y, -, rfl⟩ := hx
  exact min_le_right _ _

theorem covC_incrL_eq_zero (c d : Comb ι) {u u' : ℝ≥0} (hu : u ≤ u') (h : ∀ x ∈ c, x.2.2 ≤ u) :
    covC c (incrL d u u') = 0 := by
  induction d with
  | nil => induction c <;> simp [covC, incrL]
  | cons y d ih =>
    have h1 : incrL (y :: d) u u' = sinc y.1 y.2.1 (min y.2.2 u) (min y.2.2 u') ++ incrL d u u' := by
      simp [incrL]
    rw [h1, covC_append_right, ih, add_zero]
    refine covC_sinc_eq_zero _ _ _ _ _ fun x hx _ => ?_
    have := h x hx
    rw [min_left_comm, min_eq_left (this.trans hu), min_left_comm, min_eq_left this]

end Cov

namespace IsBrownianFamily

variable [Fintype ι] [DecidableEq ι]

theorem indep_gen (h : IsBrownianFamily W P) {S T : Type*} (c : S → Comb ι) (d : T → Comb ι)
    (hcd : ∀ s t, covC (c s) (d t) = 0) :
    Indep (⨆ s, MeasurableSpace.comap (lin W (c s)) inferInstance)
      (⨆ t, MeasurableSpace.comap (lin W (d t)) inferInstance) P := by
  have := h.indep_of_cov c d hcd
  rw [IndepFun_iff_Indep, comap_pi_eq, comap_pi_eq] at this
  exact this

theorem indep_past (h : IsBrownianFamily W P) (u : ℝ≥0) (d : Comb ι)
    (hd : ∀ c : Comb ι, (∀ x ∈ c, x.2.2 ≤ u) → covC c d = 0) :
    Indep (past W u) (MeasurableSpace.comap (lin W d) inferInstance) P := by
  have h1 := h.indep_gen (S := ι × Set.Iic u) (T := Unit) (fun p => [(1, p.1, p.2.1)]) (fun _ => d)
    fun s _ => hd _ (by
      intro x hx
      rw [List.mem_singleton] at hx
      rw [hx]; exact s.2.2)
  refine indep_of_indep_of_le_left (indep_of_indep_of_le_right h1 ?_) ?_
  · exact le_iSup (fun _ : Unit => MeasurableSpace.comap (lin W d) inferInstance) ()
  · refine iSup_le fun i => iSup_le fun r => ?_
    refine le_trans (le_of_eq ?_) (le_iSup _ (i, r))
    congr 1
    ext ω; simp

theorem covC_self_nonneg (h : IsBrownianFamily W P) (c : Comb ι) : 0 ≤ covC c c := by
  rw [← h.integral_lin_mul]; exact integral_nonneg fun ω => mul_self_nonneg _

theorem nrm_lin (h : IsBrownianFamily W P) (c : Comb ι) : nrm P (lin W c) = √(covC c c) := by
  rw [nrm, ← h.integral_lin_mul]; simp_rw [pow_two]

/-- A function of one combination has the mean of a rescaled standard normal variable. -/
theorem integral_comp_lin (h : IsBrownianFamily W P) (c : Comb ι) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E} (hf : StronglyMeasurable f) :
    ∫ ω, f (lin W c ω) ∂P = ∫ x, f (√(covC c c) * x) ∂γ := by
  have h1 := h.hasLaw_lin c
  have h2 : gaussianReal 0 (covC c c).toNNReal = γ.map fun x => √(covC c c) * x := by
    rw [gaussianReal_map_const_mul]
    congr 1
    · simp
    · ext
      simp [Real.sq_sqrt (h.covC_self_nonneg c), Real.coe_toNNReal _ (h.covC_self_nonneg c)]
  rw [← integral_map h1.aemeasurable hf.aestronglyMeasurable, h1.map_eq, h2,
    integral_map (by fun_prop) hf.aestronglyMeasurable]

theorem integral_cos_sin_lin (h : IsBrownianFamily W P) (c : Comb ι) :
    ∫ ω, Real.cos (lin W c ω) ∂P = Real.exp (-(covC c c) / 2) ∧
      ∫ ω, Real.sin (lin W c ω) ∂P = 0 := by
  have : IsProbabilityMeasure P := h.independent.isProbabilityMeasure
  have h1 := h.hasLaw_lin c
  have hm := h.measurable_lin c
  have h2 : ∫ ω, Complex.exp ((lin W c ω : ℂ) * Complex.I) ∂P =
      ((Real.exp (-(covC c c) / 2) : ℝ) : ℂ) := by
    have h3 := charFun_gaussianReal (μ := 0) (v := (covC c c).toNNReal) 1
    rw [charFun_apply_real, ← h1.map_eq, integral_map h1.aemeasurable (by fun_prop)] at h3
    simp only [Complex.ofReal_one, one_mul] at h3
    rw [h3]
    push_cast
    rw [show (((covC c c).toNNReal : ℝ≥0) : ℂ) = ((covC c c : ℝ) : ℂ) by
      rw [show (((covC c c).toNNReal : ℝ≥0) : ℂ) = (((covC c c).toNNReal : ℝ) : ℂ) from rfl,
        Real.coe_toNNReal _ (h.covC_self_nonneg c)]]
    congr 1; ring
  have hi : Integrable (fun ω => Complex.exp ((lin W c ω : ℂ) * Complex.I)) P := by
    refine Integrable.mono (integrable_const (1 : ℝ))
      ((hm.complex_ofReal.mul_const _).cexp).aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
    rw [Complex.norm_exp_ofReal_mul_I]; simp
  constructor
  · have := congrArg Complex.re h2
    rw [Complex.ofReal_re, ← RCLike.re_eq_complex_re, ← integral_re hi] at this
    rw [← this]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    simp [Complex.exp_ofReal_mul_I_re]
  · have := congrArg Complex.im h2
    rw [Complex.ofReal_im, ← RCLike.im_eq_complex_im, ← integral_im hi] at this
    rw [← this]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    simp [Complex.exp_ofReal_mul_I_im]

theorem nrm_incrL_le (h : IsBrownianFamily W P) (c : Comb ι) {u u' : ℝ≥0} (hu : u ≤ u') :
    nrm P (lin W (incrL c u u')) ≤ (c.map fun x => |x.1|).sum * √((u' : ℝ) - u) := by
  induction c with
  | nil => simp [incrL, lin, nrm]
  | cons x c ih =>
    have h1 : incrL (x :: c) u u' = sinc x.1 x.2.1 (min x.2.2 u) (min x.2.2 u') ++ incrL c u u' := by
      simp [incrL]
    have h2 : lin W (incrL (x :: c) u u') = fun ω =>
        lin W (sinc x.1 x.2.1 (min x.2.2 u) (min x.2.2 u')) ω + lin W (incrL c u u') ω := by
      ext ω; rw [h1, lin_append]
    rw [h2]
    refine (nrm_add_le (h.memLp _ (by simp)) (h.memLp _ (by simp))).trans ?_
    rw [List.map_cons, List.sum_cons, add_mul]
    refine add_le_add ?_ ih
    rw [h.nrm_lin, ← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (sq_nonneg _)]
    refine Real.sqrt_le_sqrt ?_
    have e : covC (sinc x.1 x.2.1 (min x.2.2 u) (min x.2.2 u'))
        (sinc x.1 x.2.1 (min x.2.2 u) (min x.2.2 u')) =
        x.1 ^ 2 * (((min x.2.2 u' : ℝ≥0) : ℝ) - ((min x.2.2 u : ℝ≥0) : ℝ)) := by
      have : min x.2.2 u ≤ min x.2.2 u' := min_le_min_left _ hu
      simp only [covC, sinc, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ite_true,
        min_self, min_eq_left this, min_eq_right this]
      ring
    rw [e]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    rw [← NNReal.coe_sub (min_le_min_left _ hu), ← NNReal.coe_sub hu, NNReal.coe_le_coe]
    rcases le_total x.2.2 u with h3 | h3
    · simp [min_eq_left h3, min_eq_left (h3.trans hu)]
    · rw [min_eq_right h3]; exact tsub_le_tsub_right (min_le_right _ _) _

end IsBrownianFamily

end MartingalePowerUnknownTickSizesSynthesis
