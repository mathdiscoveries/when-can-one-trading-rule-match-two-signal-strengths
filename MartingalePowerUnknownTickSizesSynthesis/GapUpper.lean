/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module


public import MartingalePowerUnknownTickSizesSynthesis.GapLow

/-!
# The gain of a binary payoff with a small conditional mean, from above

On an event of the past where the payoff has a small conditional mean, the increments of `B` outside
a ball of known radius contribute little, by a bound for their exponential moments. The later
increments of `A` keep their law under a payoff, and this bounds their contribution.
-/

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace MartingalePowerUnknownTickSizesSynthesis

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

variable {D : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {B A : Fin D → ℝ≥0 → Ω → ℝ}
  {α : ℝ}

/-- The evidence when only the increments of `B` are kept after time `s`. -/
def zB (B A : Fin D → ℝ≥0 → Ω → ℝ) (ρ : ℝ) (s : ℝ≥0) (ω : Ω) : Fin D → ℝ :=
  fun i => evid B A ρ s ω i + ρ * (B i 1 ω - B i s ω)

/-- The Euclidean norm of the increment of `B` over `[s, 1]`. -/
def nB (B : Fin D → ℝ≥0 → Ω → ℝ) (s : ℝ≥0) (ω : Ω) : ℝ := √(∑ i, (B i 1 ω - B i s ω) ^ 2)

/-- The event that the increment of `B` leaves the ball of radius `R`. -/
def far (B : Fin D → ℝ≥0 → Ω → ℝ) (s : ℝ≥0) (R : ℝ) : Set Ω := {ω | R < nB B s ω}

theorem l1_le_b1 {s : ℝ≥0} (hs : s < 1) (ω : Ω) : ∑ i, |B i 1 ω - B i s ω| ≤ b1 B s ω := by
  have h1 : 0 < √(1 - (s : ℝ)) := Real.sqrt_pos.2 (one_sub_pos hs)
  have h2 : √(1 - (s : ℝ)) ≤ 1 := Real.sqrt_le_one.2 (one_sub_le_one s)
  rw [b1, le_div_iff₀ h1]
  exact mul_le_of_le_one_right (Finset.sum_nonneg fun i _ => abs_nonneg _) h2

theorem l1_eq {s : ℝ≥0} (hs : s < 1) (ω : Ω) :
    ∑ i, |B i 1 ω - B i s ω| = √(1 - (s : ℝ)) * b1 B s ω := by
  have h1 : 0 < √(1 - (s : ℝ)) := Real.sqrt_pos.2 (one_sub_pos hs)
  rw [b1, mul_div_cancel₀ _ h1.ne']

theorem b1_nonneg (s : ℝ≥0) (ω : Ω) : 0 ≤ b1 B s ω :=
  div_nonneg (Finset.sum_nonneg fun i _ => abs_nonneg _) (Real.sqrt_nonneg _)

theorem l1_le_nB (s : ℝ≥0) (ω : Ω) : ∑ i, |B i 1 ω - B i s ω| ≤ D * nB B s ω := by
  have : ∀ i ∈ (Finset.univ : Finset (Fin D)), |B i 1 ω - B i s ω| ≤ nB B s ω := fun i _ => by
    rw [nB, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun j => (B j 1 ω - B j s ω) ^ 2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ i))
  simpa using Finset.sum_le_card_nsmul _ _ _ this

theorem abs_dot_le (a : ℝ) (ha : 0 ≤ a) (ε : Fin D → Bool) (v : Fin D → ℝ) :
    |∑ i, a * sg ε i * v i| ≤ a * ∑ i, |v i| := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [abs_mul, abs_mul, abs_sg, abs_of_nonneg ha, mul_one]

variable (h : IsBrownianFamily (Sum.elim B A) P)
include h

theorem measurable_nB (s : ℝ≥0) : Measurable (nB B s) := by
  unfold nB
  exact Real.continuous_sqrt.measurable.comp (Finset.measurable_fun_sum _ fun i _ =>
    ((h.measurable (Sum.inl i) 1).sub (h.measurable (Sum.inl i) s)).pow_const 2)

theorem measurableSet_far (s : ℝ≥0) (R : ℝ) : MeasurableSet (far B s R) :=
  measurableSet_lt measurable_const (measurable_nB h s)

/-- Exponential moments of the increment beyond its typical radius. -/
theorem far_moment {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) {M : ℝ} (hM : 0 ≤ M) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ s : ℝ≥0, s < 1 → ∀ E, MeasurableSet[past (Sum.elim B A) s] E → ∀ Y, 0 ≤ Y →
      ∀ c, P.real E * Real.exp (-Y ^ 2 / 2) ≤ c →
      ∫ ω, E.indicator 1 ω * ((far B s (√(1 - (s : ℝ)) * ((1 + δ) / (1 - δ) * Y))).indicator 1 ω *
        Real.exp (M * b1 B s ω)) ∂P ≤ K * c := by
  obtain ⟨N, hN, hN'⟩ := exists_net (D := D) hδ
  set K₁ := (N.card * 2 ^ D * Real.exp (M ^ 2 * D / 2) : ℝ) with hK₁
  have hD : (0 : ℝ) ≤ D := Nat.cast_nonneg D
  refine ⟨K₁ * Real.exp ((M * D * (1 + δ)) ^ 2 / (4 * δ)), by positivity,
    fun s hs E hE Y hY c hc => ?_⟩
  have hsr : 0 < √(1 - (s : ℝ)) := Real.sqrt_pos.2 (one_sub_pos hs)
  have h1 := tail_moment_le h hN hM hs hE (measurableSet_far h s
    (√(1 - (s : ℝ)) * ((1 + δ) / (1 - δ) * Y))) (x := (1 + δ) * Y) (by positivity) (by
      intro ω hω
      have hω' : √(1 - (s : ℝ)) * ((1 + δ) / (1 - δ) * Y) < nB B s ω := hω
      have h1δ : 0 < 1 - δ := by linarith
      have h0 : 0 ≤ √(1 - (s : ℝ)) * ((1 + δ) / (1 - δ) * Y) := by positivity
      obtain ⟨e, he, h2⟩ := hN' (fun i => B i 1 ω - B i s ω) (by
        intro hz
        have : nB B s ω = 0 := by
          rw [nB]
          have h3 : ∀ i, B i 1 ω - B i s ω = 0 := fun i => congrFun hz i
          simp [h3]
        linarith)
      refine ⟨e, he, ?_⟩
      rw [le_div_iff₀ hsr, dB_eq]
      refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left hω'.le h1δ.le).trans h2.le)
      field_simp)
  refine h1.trans ?_
  have h2 : Real.exp (M * D * ((1 + δ) * Y) - ((1 + δ) * Y) ^ 2 / 2) ≤
      Real.exp ((M * D * (1 + δ)) ^ 2 / (4 * δ)) * Real.exp (-Y ^ 2 / 2) := by
    rw [← Real.exp_add, Real.exp_le_exp]
    have h3 : M * D * (1 + δ) * Y - δ * Y ^ 2 ≤ (M * D * (1 + δ)) ^ 2 / (4 * δ) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith [sq_nonneg (M * D * (1 + δ) - 2 * δ * Y)]
    nlinarith [sq_nonneg (δ * Y)]
  have hPE : 0 ≤ P.real E := measureReal_nonneg
  calc _ ≤ P.real E * (K₁ * (Real.exp ((M * D * (1 + δ)) ^ 2 / (4 * δ)) *
        Real.exp (-Y ^ 2 / 2))) := by gcongr
    _ = K₁ * Real.exp ((M * D * (1 + δ)) ^ 2 / (4 * δ)) * (P.real E * Real.exp (-Y ^ 2 / 2)) := by
        ring
    _ ≤ _ := by gcongr

omit h in
theorem exp_zB_eq (ρ : ℝ) (s : ℝ≥0) (v : Fin D → ℝ) (ω : Ω) :
    Real.exp (∑ i, v i * evid B A ρ 1 ω i) = Real.exp (∑ i, v i * zB B A ρ s ω i) *
      Real.exp (lin (Sum.elim B A) (dC 0 (fun i => √(1 - ρ ^ 2) * v i) s) ω) := by
  rw [← Real.exp_add, lin_dC, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [evid_one ρ s, zB, Pi.zero_apply]; ring

theorem integral_exp_sub_one_sq (c : Comb (Fin D ⊕ Fin D)) :
    ∫ ω, (Real.exp (lin (Sum.elim B A) c ω) - 1) ^ 2 ∂P ≤
      2 * covC c c * Real.exp (2 * covC c c) := by
  have : IsProbabilityMeasure P := h.independent.isProbabilityMeasure
  have e1 : ∀ ω, (Real.exp (lin (Sum.elim B A) c ω) - 1) ^ 2 =
      (Real.exp (lin (Sum.elim B A) (c ++ c) ω) - 2 * Real.exp (lin (Sum.elim B A) c ω)) + 1 := by
    intro ω; rw [lin_append, Real.exp_add]; ring
  have i1 := integrable_exp_lin h (c ++ c)
  have i2 := (integrable_exp_lin h c).const_mul 2
  have i3 : Integrable (fun ω => Real.exp (lin (Sum.elim B A) (c ++ c) ω) -
    2 * Real.exp (lin (Sum.elim B A) c ω)) P := i1.sub i2
  simp only [e1]
  rw [integral_add i3 (integrable_const _), integral_sub i1 i2, integral_const_mul,
    integral_exp_lin h]
  have h3 := one_le_integral_exp h c
  have h0 := h.covC_self_nonneg c
  have h4 : covC (c ++ c) (c ++ c) / 2 = 2 * covC c c := by
    rw [covC_append_left, covC_append_right]; ring
  have h6 := Real.add_one_le_exp (-(2 * covC c c))
  have h7 : Real.exp (2 * covC c c) * Real.exp (-(2 * covC c c)) = 1 := by
    rw [← Real.exp_add]; simp
  have h9 := Real.exp_pos (2 * covC c c)
  simp only [integral_const, probReal_univ, one_smul]
  rw [h4]; nlinarith

end MartingalePowerUnknownTickSizesSynthesis
