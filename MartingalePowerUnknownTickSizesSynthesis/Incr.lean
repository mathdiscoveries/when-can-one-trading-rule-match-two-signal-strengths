/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module


public import MartingalePowerUnknownTickSizesSynthesis.Splice

/-!
# The increment after a fixed time

Linear forms of the increments of `B` and `A` over `[s, 1]`: their covariances, exponential
moments and independence from the past.
-/

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace MartingalePowerUnknownTickSizesSynthesis

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

section General

variable {ι : Type*} [DecidableEq ι]

theorem covC_flatMap_left {κ : Type*} (l : List κ) (f : κ → Comb ι) (d : Comb ι) :
    covC (l.flatMap f) d = (l.map fun k => covC (f k) d).sum := by
  induction l with
  | nil => simp [covC]
  | cons k l ih => rw [List.flatMap_cons, covC_append_left, ih, List.map_cons, List.sum_cons]

theorem covC_sinc_self (a b : ℝ) (i : ι) {s t : ℝ≥0} (hst : s ≤ t) :
    covC (sinc a i s t) (sinc b i s t) = a * b * ((t : ℝ) - s) := by
  simp only [covC, sinc, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ite_true,
    min_self, min_eq_left hst, min_eq_right hst]
  ring

theorem covC_sinc_ne (a b : ℝ) {i j : ι} (hij : i ≠ j) (s t : ℝ≥0) :
    covC (sinc a i s t) (sinc b j s t) = 0 := by
  simp [covC, sinc, hij]

end General

variable {D : ℕ}

/-- The combination `∑ pᵢ (Bᵢ(1) - Bᵢ(s)) + ∑ qᵢ (Aᵢ(1) - Aᵢ(s))`. -/
def dC (p q : Fin D → ℝ) (s : ℝ≥0) : Comb (Fin D ⊕ Fin D) :=
  (List.finRange D).flatMap fun i => sinc (p i) (Sum.inl i) s 1 ++ sinc (q i) (Sum.inr i) s 1

theorem covC_dC (p q p' q' : Fin D → ℝ) {s : ℝ≥0} (hs : s ≤ 1) :
    covC (dC p q s) (dC p' q' s) = (∑ i, p i * p' i + ∑ i, q i * q' i) * (1 - (s : ℝ)) := by
  have h1 : ∀ i j : Fin D, covC (sinc (p i) (Sum.inl i) s 1 ++ sinc (q i) (Sum.inr i) s 1)
      (sinc (p' j) (Sum.inl j) s 1 ++ sinc (q' j) (Sum.inr j) s 1) =
      if i = j then (p i * p' j + q i * q' j) * (1 - (s : ℝ)) else 0 := by
    intro i j
    rw [covC_append_left, covC_append_right, covC_append_right,
      covC_sinc_ne (i := Sum.inl i) (j := Sum.inr j) _ _ (by simp),
      covC_sinc_ne (i := Sum.inr i) (j := Sum.inl j) _ _ (by simp)]
    by_cases hij : i = j
    · subst hij
      rw [covC_sinc_self _ _ _ hs, covC_sinc_self _ _ _ hs, ite_eq_left rfl]; push_cast; ring
    · rw [covC_sinc_ne _ _ (by simpa using hij), covC_sinc_ne _ _ (by simpa using hij), ite_eq_right hij]
      ring
  have h2 : ∀ i : Fin D, covC (sinc (p i) (Sum.inl i) s 1 ++ sinc (q i) (Sum.inr i) s 1)
      (dC p' q' s) = (p i * p' i + q i * q' i) * (1 - (s : ℝ)) := by
    intro i
    rw [covC_comm, dC, covC_flatMap_left]
    simp_rw [covC_comm _ (sinc (p i) (Sum.inl i) s 1 ++ sinc (q i) (Sum.inr i) s 1), h1]
    rw [← List.ofFn_eq_map, List.sum_ofFn, Finset.sum_ite_eq]; simp
  rw [dC, covC_flatMap_left]
  simp_rw [h2]
  rw [← List.ofFn_eq_map, List.sum_ofFn, ← Finset.sum_mul, Finset.sum_add_distrib]

theorem covC_past_dC (c : Comb (Fin D ⊕ Fin D)) (p q : Fin D → ℝ) {s : ℝ≥0} (hs : s ≤ 1)
    (hc : ∀ x ∈ c, x.2.2 ≤ s) : covC c (dC p q s) = 0 := by
  rw [covC_comm, dC, covC_flatMap_left]
  refine List.sum_eq_zero fun y hy => ?_
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hy
  have h1 : ∀ a j, covC c (sinc a j s 1) = 0 := fun a j =>
    covC_sinc_eq_zero c a j s 1 fun x hx _ => by
      rw [min_eq_left (hc x hx), min_eq_left ((hc x hx).trans hs)]
  rw [covC_append_left, covC_comm, h1, covC_comm, h1, add_zero]

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {B A : Fin D → ℝ≥0 → Ω → ℝ}

theorem lin_dC (p q : Fin D → ℝ) (s : ℝ≥0) (ω : Ω) : lin (Sum.elim B A) (dC p q s) ω =
    ∑ i, p i * (B i 1 ω - B i s ω) + ∑ i, q i * (A i 1 ω - A i s ω) := by
  have h1 : ∀ l : List (Fin D), lin (Sum.elim B A)
      (l.flatMap fun i => sinc (p i) (Sum.inl i) s 1 ++ sinc (q i) (Sum.inr i) s 1) ω =
      (l.map fun i => p i * (B i 1 ω - B i s ω) + q i * (A i 1 ω - A i s ω)).sum := by
    intro l
    induction l with
    | nil => simp
    | cons i l ih =>
      rw [List.flatMap_cons, lin_append, lin_append, ih, lin_sinc, lin_sinc, List.map_cons,
        List.sum_cons]; rfl
  rw [dC, h1, ← List.ofFn_eq_map, List.sum_ofFn, Finset.sum_add_distrib]

theorem measurable_fut_dC (p q : Fin D → ℝ) {s : ℝ≥0} (hs : s ≤ 1) :
    Measurable[fut (Sum.elim B A) Set.univ s] (lin (Sum.elim B A) (dC p q s)) := by
  have e : lin (Sum.elim B A) (dC p q s) = fun ω =>
      ∑ i, p i * ((Sum.elim B A) (Sum.inl i) 1 ω - (Sum.elim B A) (Sum.inl i) s ω) +
      ∑ i, q i * ((Sum.elim B A) (Sum.inr i) 1 ω - (Sum.elim B A) (Sum.inr i) s ω) :=
    funext fun ω => lin_dC p q s ω
  rw [e]
  refine Measurable.add ?_ ?_ <;>
  exact Finset.measurable_fun_sum _ fun i _ =>
    (measurable_fut (Set.mem_univ _) le_rfl hs).const_mul _

theorem measurable_futB_dC (p : Fin D → ℝ) {s : ℝ≥0} (hs : s ≤ 1) :
    Measurable[fut (Sum.elim B A) (Set.range Sum.inl) s] (lin (Sum.elim B A) (dC p 0 s)) := by
  have e : lin (Sum.elim B A) (dC p 0 s) = fun ω =>
      ∑ i, p i * ((Sum.elim B A) (Sum.inl i) 1 ω - (Sum.elim B A) (Sum.inl i) s ω) :=
    funext fun ω => by rw [lin_dC]; simp
  rw [e]
  exact Finset.measurable_fun_sum _ fun i _ => (measurable_fut (Set.mem_range_self i) le_rfl hs).const_mul _

theorem measurable_past_dC (p q : Fin D → ℝ) {s : ℝ≥0} (hs : s ≤ 1) :
    Measurable[past (Sum.elim B A) 1] (lin (Sum.elim B A) (dC p q s)) := by
  have e : lin (Sum.elim B A) (dC p q s) = fun ω =>
      ∑ i, p i * ((Sum.elim B A) (Sum.inl i) 1 ω - (Sum.elim B A) (Sum.inl i) s ω) +
      ∑ i, q i * ((Sum.elim B A) (Sum.inr i) 1 ω - (Sum.elim B A) (Sum.inr i) s ω) :=
    funext fun ω => lin_dC p q s ω
  rw [e]
  refine Measurable.add ?_ ?_ <;>
  exact Finset.measurable_fun_sum _ fun i _ =>
    ((measurable_past _ le_rfl).sub (measurable_past _ hs)).const_mul _

variable (h : IsBrownianFamily (Sum.elim B A) P)
include h

/-- The exponential moment of a combination. -/
theorem integral_exp_lin (c : Comb (Fin D ⊕ Fin D)) :
    ∫ ω, Real.exp (lin (Sum.elim B A) c ω) ∂P = Real.exp (covC c c / 2) := by
  have h1 := h.hasLaw_lin c
  have h2 := congrFun (mgf_id_gaussianReal (μ := 0) (v := (covC c c).toNNReal)) 1
  rw [mgf, ← h1.map_eq, integral_map h1.aemeasurable (by fun_prop)] at h2
  simp only [id, one_mul, mul_one, one_pow, zero_add] at h2
  rw [h2, Real.coe_toNNReal _ (h.covC_self_nonneg c)]

theorem integrable_exp_lin (c : Comb (Fin D ⊕ Fin D)) :
    Integrable (fun ω => Real.exp (lin (Sum.elim B A) c ω)) P :=
  have : IsProbabilityMeasure P := h.independent.isProbabilityMeasure
  (h.memLp_exp c (p := 1) ENNReal.one_ne_top).integrable le_rfl

theorem one_le_integral_exp (c : Comb (Fin D ⊕ Fin D)) :
    1 ≤ ∫ ω, Real.exp (lin (Sum.elim B A) c ω) ∂P := by
  rw [integral_exp_lin h]
  exact Real.one_le_exp (div_nonneg (h.covC_self_nonneg c) (by norm_num))

/-- The past together with some increments is independent of an uncorrelated increment. -/
theorem indep_past_dC (p q p' q' : Fin D → ℝ) {s : ℝ≥0} (hs : s ≤ 1)
    (h0 : ∑ i, p i * p' i + ∑ i, q i * q' i = 0) :
    Indep (past (Sum.elim B A) s ⊔ MeasurableSpace.comap (lin (Sum.elim B A) (dC p q s)) inferInstance)
      (MeasurableSpace.comap (lin (Sum.elim B A) (dC p' q' s)) inferInstance) P := by
  have h1 := h.indep_gen (S := ((Fin D ⊕ Fin D) × Set.Iic s) ⊕ Unit) (T := Unit)
    (Sum.elim (fun p => [(1, p.1, p.2.1)]) fun _ => dC p q s) (fun _ => dC p' q' s) (by
      rintro (⟨i, r, hr⟩ | _) _
      · refine covC_past_dC _ _ _ hs fun x hx => ?_
        simp only [Sum.elim_inl, List.mem_singleton] at hx
        rw [hx]; exact hr
      · simp only [Sum.elim_inr]
        rw [covC_dC _ _ _ _ hs, h0, zero_mul])
  refine indep_of_indep_of_le_left (indep_of_indep_of_le_right h1 ?_) ?_
  · exact le_iSup (fun _ : Unit =>
      MeasurableSpace.comap (lin (Sum.elim B A) (dC p' q' s)) inferInstance) ()
  · refine sup_le (iSup_le fun i => iSup_le fun r => ?_) ?_
    · refine le_trans (le_of_eq ?_) (le_iSup _ (Sum.inl (i, r)))
      congr 1
      ext ω; simp [lin]
    · exact le_iSup (fun x : ((Fin D ⊕ Fin D) × Set.Iic s) ⊕ Unit =>
        MeasurableSpace.comap (lin (Sum.elim B A) (Sum.elim (fun p => [((1 : ℝ), p.1, p.2.1)])
          (fun _ => dC p q s) x)) inferInstance) (Sum.inr ())

end MartingalePowerUnknownTickSizesSynthesis
