/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import MartingalePowerUnknownTickSizesSynthesis.Gauss
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Probability.Independence.Integration

/-!
# Mean-square calculus

The mean-square norm of a real function, its triangle and Cauchy-Schwarz inequalities, and sums of
pairwise orthogonal functions.
-/

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace MartingalePowerUnknownTickSizesSynthesis

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}

/-- The mean-square norm. -/
def nrm (P : Measure Ω) (f : Ω → ℝ) : ℝ := √(∫ ω, f ω ^ 2 ∂P)

theorem nrm_nonneg (f : Ω → ℝ) : 0 ≤ nrm P f := Real.sqrt_nonneg _

theorem nrm_sq (f : Ω → ℝ) : nrm P f ^ 2 = ∫ ω, f ω ^ 2 ∂P :=
  Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)

theorem nrm_congr {f g : Ω → ℝ} (h : f =ᵐ[P] g) : nrm P f = nrm P g := by
  unfold nrm; congr 1; exact integral_congr_ae (h.mono fun ω hω => by simp [hω])

theorem norm_toLp {f : Ω → ℝ} (hf : MemLp f 2 P) : ‖hf.toLp f‖ = nrm P f := by
  rw [nrm, ← Real.sqrt_sq (norm_nonneg (hf.toLp f)), ← real_inner_self_eq_norm_sq, L2.inner_def]
  congr 1
  refine integral_congr_ae (hf.coeFn_toLp.mono fun ω hω => ?_)
  simp [hω, pow_two]

theorem integrable_mul' {f g : Ω → ℝ} (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    Integrable (fun ω => f ω * g ω) P := MemLp.integrable_mul (p := 2) (q := 2) hf hg

theorem abs_integral_mul_le {f g : Ω → ℝ} (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    |∫ ω, f ω * g ω ∂P| ≤ nrm P f * nrm P g := by
  rw [← norm_toLp hf, ← norm_toLp hg]
  refine le_trans (le_of_eq ?_) (abs_real_inner_le_norm _ _)
  rw [L2.inner_def]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with ω h1 h2
  simp [h1, h2, mul_comm]

theorem nrm_add_le {f g : Ω → ℝ} (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    nrm P (fun ω => f ω + g ω) ≤ nrm P f + nrm P g := by
  rw [← norm_toLp hf, ← norm_toLp hg, ← norm_toLp (f := fun ω => f ω + g ω) (hf.add hg)]
  exact (le_of_eq (by rfl)).trans (norm_add_le (hf.toLp f) (hg.toLp g))

theorem nrm_const_mul (c : ℝ) (f : Ω → ℝ) : nrm P (fun ω => c * f ω) = |c| * nrm P f := by
  unfold nrm
  simp_rw [mul_pow]
  rw [integral_const_mul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]

theorem nrm_neg (f : Ω → ℝ) : nrm P (fun ω => -f ω) = nrm P f := by simp [nrm]

theorem nrm_sub_le {f g : Ω → ℝ} (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    nrm P (fun ω => f ω - g ω) ≤ nrm P f + nrm P g := by
  have := nrm_add_le hf hg.neg
  simpa [sub_eq_add_neg, nrm] using this

theorem nrm_le_of_sq_le {f g : Ω → ℝ} (hg : Integrable (fun ω => g ω ^ 2) P)
    (h : ∀ᵐ ω ∂P, f ω ^ 2 ≤ g ω ^ 2) : nrm P f ≤ nrm P g := by
  by_cases hf : Integrable (fun ω => f ω ^ 2) P
  · exact Real.sqrt_le_sqrt (integral_mono_ae hf hg h)
  · unfold nrm; rw [integral_undef hf]; simp

theorem integral_abs_le_nrm [IsProbabilityMeasure P] {f : Ω → ℝ} (hf : MemLp f 2 P) :
    ∫ ω, |f ω| ∂P ≤ nrm P f := by
  have h1 := abs_integral_mul_le (P := P) hf.abs (memLp_const (1 : ℝ))
  simp only [mul_one] at h1
  have h2 : nrm P (fun _ : Ω => (1 : ℝ)) = 1 := by simp [nrm]
  have h3 : nrm P (fun ω => |f ω|) = nrm P f := by simp [nrm]
  have h4 : ∫ ω, |f ω| ∂P ≤ |∫ ω, |f ω| ∂P| := le_abs_self _
  calc _ ≤ _ := h4
    _ ≤ nrm P (fun ω => |f ω|) * nrm P (fun _ : Ω => (1 : ℝ)) := h1
    _ = _ := by rw [h2, h3, mul_one]

theorem nrm_sum_le {κ : Type*} (s : Finset κ) (f : κ → Ω → ℝ) (hf : ∀ k ∈ s, MemLp (f k) 2 P) :
    nrm P (fun ω => ∑ k ∈ s, f k ω) ≤ ∑ k ∈ s, nrm P (f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [nrm]
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    refine (nrm_add_le (hf a (by simp)) (memLp_finsetSum s fun k hk => hf k (by simp [hk]))).trans ?_
    gcongr
    exact ih fun k hk => hf k (by simp [hk])

/-- Pythagoras for finitely many pairwise orthogonal functions. -/
theorem integral_sq_sum_orth (N : ℕ) (f : ℕ → Ω → ℝ) (hf : ∀ k < N, MemLp (f k) 2 P)
    (horth : ∀ j k, j < k → k < N → ∫ ω, f j ω * f k ω ∂P = 0) :
    ∫ ω, (∑ k ∈ Finset.range N, f k ω) ^ 2 ∂P = ∑ k ∈ Finset.range N, ∫ ω, f k ω ^ 2 ∂P := by
  induction N with
  | zero => simp
  | succ N ih =>
    have h1 : MemLp (fun ω => ∑ k ∈ Finset.range N, f k ω) 2 P :=
      memLp_finsetSum _ fun k hk => hf k (by have := Finset.mem_range.1 hk; omega)
    have h2 := hf N (by omega)
    have h3 : ∫ ω, (∑ k ∈ Finset.range N, f k ω) * f N ω ∂P = 0 := by
      simp_rw [Finset.sum_mul]
      rw [integral_finsetSum _ fun k hk =>
        integrable_mul' (hf k (by have := Finset.mem_range.1 hk; omega)) h2]
      exact Finset.sum_eq_zero fun k hk => horth k N (Finset.mem_range.1 hk) (by omega)
    simp_rw [Finset.sum_range_succ]
    have e : ∀ ω, (∑ k ∈ Finset.range N, f k ω + f N ω) ^ 2 =
        (∑ k ∈ Finset.range N, f k ω) ^ 2 + 2 * ((∑ k ∈ Finset.range N, f k ω) * f N ω)
          + f N ω ^ 2 := fun ω => by ring
    simp_rw [e]
    have h4 : Integrable (fun ω => (∑ k ∈ Finset.range N, f k ω) ^ 2 +
        2 * ((∑ k ∈ Finset.range N, f k ω) * f N ω)) P :=
      h1.integrable_sq.add ((integrable_mul' h1 h2).const_mul 2)
    rw [integral_add h4 h2.integrable_sq,
      integral_add h1.integrable_sq ((integrable_mul' h1 h2).const_mul 2), integral_const_mul, h3,
      ih (fun k hk => hf k (by omega)) fun j k hjk hk => horth j k hjk (by omega)]
    ring

theorem memLp_bdd_mul {f g : Ω → ℝ} {C : ℝ} (hf : AEStronglyMeasurable f P) (hC : ∀ ω, |f ω| ≤ C)
    (hg : MemLp g 2 P) : MemLp (fun ω => f ω * g ω) 2 P := by
  refine (hg.const_mul C).mono (hf.mul hg.aestronglyMeasurable) (Eventually.of_forall fun ω => ?_)
  have h0 : 0 ≤ C := (abs_nonneg _).trans (hC ω)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg h0]
  exact mul_le_mul_of_nonneg_right (hC ω) (abs_nonneg _)

theorem memLp_of_abs_le [IsFiniteMeasure P] {f : Ω → ℝ} {C : ℝ} (hf : AEStronglyMeasurable f P)
    (hC : ∀ ω, |f ω| ≤ C) {p : ℝ≥0∞} : MemLp f p P :=
  MemLp.of_bound hf C (Eventually.of_forall hC)

end MartingalePowerUnknownTickSizesSynthesis
