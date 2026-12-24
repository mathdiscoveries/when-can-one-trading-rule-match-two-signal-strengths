/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module


public import MartingalePowerUnknownTickSizesSynthesis.Grid
public import MartingalePowerUnknownTickSizesSynthesis.GaussMoments
public import Mathlib.MeasureTheory.Measure.LevyConvergence
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Weak convergence of finitely many values of the discrete paths at times in `[0, 1]`
-/

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace MartingalePowerUnknownTickSizesSynthesis

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators NNReal ENNReal BoundedContinuousFunction

variable {R : Finset ℝ}

section Law

variable {m n : ℕ} {E : Type*} [MeasurableSpace E] {ν : {r // r ∈ R} → ℝ}

/-- The law of a function of the record under the reference law. -/
def lawOf (ν : {r // r ∈ R} → ℝ) (X : Rec R m n → E) : Measure E :=
  ∑ ω, ENNReal.ofReal (p0 ν ω) • Measure.dirac (X ω)

theorem isProb_lawOf (h : IsLaw ν) (X : Rec R m n → E) : IsProbabilityMeasure (lawOf ν X) := by
  constructor
  simp only [lawOf, Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply, measure_univ,
    smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg fun ω _ => p0_nonneg h ω]
  have := E0_const (m := m) (n := n) h 1
  simp only [E0, mul_one] at this
  rw [this, ENNReal.ofReal_one]

theorem integral_lawOf [TopologicalSpace E] [BorelSpace E] {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] (h : IsLaw ν) (X : Rec R m n → E) {f : E → F}
    (hf : StronglyMeasurable f) : ∫ x, f x ∂(lawOf ν X) = ∑ ω, p0 ν ω • f (X ω) := by
  have h1 : ∀ x : E, Integrable f (Measure.dirac x) := fun x =>
    ⟨hf.aestronglyMeasurable, by
      rw [HasFiniteIntegral, lintegral_dirac' _ hf.enorm]; exact enorm_lt_top⟩
  rw [lawOf, integral_finsetSum_measure fun ω _ => (h1 _).smul_measure ENNReal.ofReal_ne_top]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [integral_smul_measure, integral_dirac' _ _ hf, ENNReal.toReal_ofReal (p0_nonneg h ω)]

end Law

variable {D : ℕ}

/-- The values of a path at finitely many points. -/
def vals (s : Finset ((Fin D ⊕ Fin D) × ℝ≥0)) (w : Fin D ⊕ Fin D → ℝ≥0 → ℝ) : s → ℝ :=
  fun p => w p.1.1 p.1.2

/-- The combination with given coefficients at the points of `s`. -/
def cmb (s : Finset ((Fin D ⊕ Fin D) × ℝ≥0)) (t : s → ℝ) : Comb (Fin D ⊕ Fin D) :=
  (Finset.univ : Finset s).toList.map fun p => (t p, p.1.1, p.1.2)

theorem lin_cmb {Ω : Type*} (W : Fin D ⊕ Fin D → ℝ≥0 → Ω → ℝ) (s : Finset ((Fin D ⊕ Fin D) × ℝ≥0))
    (t : s → ℝ) (ω : Ω) : lin W (cmb s t) ω = ∑ p, t p * vals s (fun x r => W x r ω) p := by
  rw [lin, cmb, List.map_map]
  exact Finset.sum_map_toList _ _

theorem cmb_le {s : Finset ((Fin D ⊕ Fin D) × ℝ≥0)} (hs : ∀ p ∈ s, p.2 ≤ 1) (t : s → ℝ) :
    ∀ x ∈ cmb s t, x.2.2 ≤ 1 := by
  intro x hx
  obtain ⟨p, -, rfl⟩ := List.mem_map.1 hx
  exact hs _ p.2

variable {G : Grid D} {νs : ℕ → {r // r ∈ R} → ℝ} {b a : ℕ → Tk R → ℝ} {κ : ℝ}
  {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {W : Fin D ⊕ Fin D → ℝ≥0 → Ω → ℝ}

theorem measurable_vals (h : IsBrownianFamily W P) (s : Finset ((Fin D ⊕ Fin D) × ℝ≥0)) :
    Measurable fun ω => vals s fun x r => W x r ω :=
  Measurable.of_eval fun p => h.measurable _ _

theorem integral_cexp_lin (h : IsBrownianFamily W P) (d : Comb (Fin D ⊕ Fin D)) :
    ∫ ω, Complex.exp ((lin W d ω : ℝ) * Complex.I) ∂P = ((Real.exp (-(covC d d / 2)) : ℝ) : ℂ) := by
  have h1 := h.hasLaw_lin d
  have h2 : charFun (P.map (lin W d)) 1 = ∫ ω, Complex.exp ((lin W d ω : ℝ) * Complex.I) ∂P := by
    rw [charFun_apply, integral_map (h.measurable_lin d).aemeasurable
      (by fun_prop)]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    simp
  rw [← h2, h1.map_eq, charFun_gaussianReal]
  have h0 := h.covC_self_nonneg d
  rw [Complex.ofReal_exp]
  congr 1
  simp only [Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul, one_pow, mul_one, zero_sub]
  rw [show (((covC d d).toNNReal : ℝ≥0) : ℂ) = ((covC d d : ℝ) : ℂ) by
    exact congrArg (fun x : ℝ => (x : ℂ)) (Real.coe_toNNReal _ h0)]
  push_cast; ring

/-- Bounded continuous functions of finitely many path values converge in mean. -/
theorem weak_lim (hG : G.OK R) (hκ : 0 ≤ κ) (hs : Scores νs b a κ) (h : IsBrownianFamily W P)
    {s : Finset ((Fin D ⊕ Fin D) × ℝ≥0)} (hs1 : ∀ p ∈ s, p.2 ≤ 1) (g : (s → ℝ) →ᵇ ℝ) :
    Tendsto (fun i => E0 (νs i) fun ω => g (vals s fun x r => pth G b a i x r ω)) atTop
      (𝓝 (∫ ω, g (vals s fun x r => W x r ω) ∂P)) := by
  have hP : IsProbabilityMeasure P := h.independent.isProbabilityMeasure
  let e := (PiLp.homeomorph 2 (fun _ : s => ℝ)).symm
  let X : (i : ℕ) → Rec R (G.m i) (G.n i) → EuclideanSpace ℝ s := fun i ω =>
    e (vals s fun x r => pth G b a i x r ω)
  let Y : Ω → EuclideanSpace ℝ s := fun ω => e (vals s fun x r => W x r ω)
  have mY : Measurable Y := e.continuous.measurable.comp (measurable_vals h s)
  let μ : ℕ → ProbabilityMeasure (EuclideanSpace ℝ s) := fun i =>
    ⟨lawOf (νs i) (X i), isProb_lawOf (hs.law i) _⟩
  let μ₀ : ProbabilityMeasure (EuclideanSpace ℝ s) :=
    ⟨P.map Y, (Measure.isProbabilityMeasure_map_iff mY.aemeasurable).2 hP⟩
  have hinner : ∀ (v : s → ℝ) (t : EuclideanSpace ℝ s), inner ℝ (e v) t = ∑ p, t p * v p :=
    fun v t => by
      rw [PiLp.inner_apply]
      exact Finset.sum_congr rfl fun p _ => by simp [e, PiLp.homeomorph]
  have hconv : Tendsto μ atTop (𝓝 μ₀) := by
    refine ProbabilityMeasure.tendsto_of_tendsto_charFun fun t => ?_
    set d := cmb s (fun p => t p) with hd
    have hd1 : ∀ x ∈ d, x.2.2 ≤ 1 := cmb_le hs1 _
    have h1 : charFun (μ₀ : Measure (EuclideanSpace ℝ s)) t =
        ((Real.exp (-(covC d d / 2)) : ℝ) : ℂ) := by
      change charFun (P.map Y) t = _
      rw [charFun_apply, integral_map mY.aemeasurable (by fun_prop), ← integral_cexp_lin h d]
      refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
      simp only [Y]
      rw [hinner, hd, lin_cmb]
    have h2 : ∀ i, charFun (μ i : Measure (EuclideanSpace ℝ s)) t =
        ((E0 (νs i) fun ω => Real.cos (0 + lin (pth G b a i) d ω) : ℝ) : ℂ) +
        ((E0 (νs i) fun ω => Real.cos (-(Real.pi / 2) + lin (pth G b a i) d ω) : ℝ) : ℂ) *
          Complex.I := fun i => by
      change charFun (lawOf (νs i) (X i)) t = _
      rw [charFun_apply, integral_lawOf (hs.law i) _
        (Continuous.stronglyMeasurable (by fun_prop)), E0, E0]
      push_cast
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ω _ => ?_
      simp only [X]
      have h3 : Real.cos (-(Real.pi / 2) + lin (pth G b a i) d ω) =
          Real.sin (lin (pth G b a i) d ω) := by
        rw [neg_add_eq_sub, Real.cos_sub_pi_div_two]
      have h4 : (Complex.cos (-(Real.pi / 2) + lin (pth G b a i) d ω) : ℂ) =
          Complex.sin (lin (pth G b a i) d ω) := by
        have := congrArg (fun x : ℝ => (x : ℂ)) h3
        push_cast at this
        exact this
      rw [hinner, ← lin_cmb (pth G b a i) s (fun p => t p) ω, ← hd, Complex.exp_mul_I, h4,
        Complex.real_smul]
      simp only [zero_add]; ring
    rw [h1]
    simp only [h2]
    have h5 := cos_lim (b := b) (a := a) hG hκ hs d hd1 0
    have h6 := cos_lim (b := b) (a := a) hG hκ hs d hd1 (-(Real.pi / 2))
    rw [Real.cos_zero, one_mul] at h5
    rw [Real.cos_neg, Real.cos_pi_div_two, zero_mul] at h6
    have h7 := ((Complex.continuous_ofReal.tendsto _).comp h5).add
      (((Complex.continuous_ofReal.tendsto _).comp h6).mul_const Complex.I)
    simpa using h7
  have h1 := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hconv)
    (g.compContinuous ⟨e.symm, e.symm.continuous⟩)
  have h2 : ∀ i, ∫ x, (g.compContinuous ⟨e.symm, e.symm.continuous⟩) x ∂(μ i : Measure _) =
      E0 (νs i) fun ω => g (vals s fun x r => pth G b a i x r ω) := fun i => by
    change ∫ x, _ ∂(lawOf (νs i) (X i)) = _
    rw [integral_lawOf (hs.law i) _ (BoundedContinuousFunction.continuous _).stronglyMeasurable, E0]
    exact Finset.sum_congr rfl fun ω _ => by simp [X]
  have h3 : ∫ x, (g.compContinuous ⟨e.symm, e.symm.continuous⟩) x ∂(μ₀ : Measure _) =
      ∫ ω, g (vals s fun x r => W x r ω) ∂P := by
    change ∫ x, _ ∂(P.map Y) = _
    rw [integral_map mY.aemeasurable (BoundedContinuousFunction.continuous _).aestronglyMeasurable]
    exact integral_congr_ae (Eventually.of_forall fun ω => by simp [Y])
  simp only [h2, h3] at h1
  exact h1

end MartingalePowerUnknownTickSizesSynthesis
