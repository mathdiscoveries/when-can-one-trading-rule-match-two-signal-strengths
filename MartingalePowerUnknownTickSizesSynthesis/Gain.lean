/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module


public import MartingalePowerUnknownTickSizesSynthesis.Threshold

/-!
# The gain of a threshold payoff

The weight is an average of exponentials. The increments that are uncorrelated with the traded
direction can only increase the mean of each exponential.
-/

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace MartingalePowerUnknownTickSizesSynthesis

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

variable {D : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {B A : Fin D → ℝ≥0 → Ω → ℝ}
  {α : ℝ}

/-- The sign vector of a point of the cube, as reals. -/
def sg (ε : Fin D → Bool) : Fin D → ℝ := fun i => sgn (ε i)

theorem sg_sq (ε : Fin D → Bool) (i : Fin D) : sg ε i ^ 2 = 1 := by
  unfold sg sgn; split_ifs <;> norm_num

theorem abs_sg (ε : Fin D → Bool) (i : Fin D) : |sg ε i| = 1 := by
  unfold sg sgn; split_ifs <;> norm_num

theorem ch_eq (b : ℝ) (z : Fin D → ℝ) :
    ch b z = (1 / 2) ^ D * ∑ ε : Fin D → Bool, Real.exp (∑ i, b * sg ε i * z i) := by
  rw [ch_eq_sum]; simp_rw [Finset.mul_sum, mul_assoc]; rfl

theorem evid_one (ρ : ℝ) (s : ℝ≥0) (ω : Ω) (i : Fin D) : evid B A ρ 1 ω i =
    evid B A ρ s ω i + ρ * (B i 1 ω - B i s ω) + √(1 - ρ ^ 2) * (A i 1 ω - A i s ω) := by
  unfold evid; ring

/-- The point reached at time one when only the increment in the direction `e` is kept. -/
def zdir (B A : Fin D → ℝ≥0 → Ω → ℝ) (ρ : ℝ) (s : ℝ≥0) (e : Fin D → ℝ) (ω : Ω) : Fin D → ℝ :=
  fun i => evid B A ρ s ω i + ρ * dB B A s e ω * e i

theorem dot_evid_one (ρ : ℝ) (s : ℝ≥0) (e v : Fin D → ℝ) (ω : Ω) :
    ∑ i, v i * evid B A ρ 1 ω i = ∑ i, v i * zdir B A ρ s e ω i +
      lin (Sum.elim B A) (dC (fun i => ρ * (v i - (∑ j, v j * e j) * e i))
        (fun i => √(1 - ρ ^ 2) * v i) s) ω := by
  rw [lin_dC]
  simp only [zdir, dB_eq, evid_one ρ s ω]
  have e1 : ∑ i, v i * (evid B A ρ s ω i + ρ * (∑ j, e j * (B j 1 ω - B j s ω)) * e i) =
      ∑ i, v i * evid B A ρ s ω i + ∑ i, ρ * (∑ j, v j * e j) * e i * (B i 1 ω - B i s ω) := by
    simp_rw [mul_add, Finset.sum_add_distrib]
    congr 1
    have e2 : ∀ i, v i * (ρ * (∑ j, e j * (B j 1 ω - B j s ω)) * e i) =
        (ρ * ∑ j, e j * (B j 1 ω - B j s ω)) * (v i * e i) := fun i => by ring
    have e3 : ∀ i, ρ * (∑ j, v j * e j) * e i * (B i 1 ω - B i s ω) =
        (ρ * ∑ j, v j * e j) * (e i * (B i 1 ω - B i s ω)) := fun i => by ring
    simp_rw [e2, e3, ← Finset.mul_sum]; ring
  rw [e1, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => by ring

variable (h : IsBrownianFamily (Sum.elim B A) P)
include h

theorem exists_comb_evid (ρ : ℝ) (t : ℝ≥0) (v : Fin D → ℝ) : ∃ c : Comb (Fin D ⊕ Fin D),
    (∀ ω, lin (Sum.elim B A) c ω = ∑ i, v i * evid B A ρ t ω i) := by
  obtain ⟨d, hd⟩ := IsBrownianFamily.exists_comb_sum (W := Sum.elim B A) v (fun i => evC ρ t i)
  exact ⟨d, fun ω => by rw [hd]; simp only [evid_eq]⟩

theorem memLp_exp_evid (ρ : ℝ) (t : ℝ≥0) (v : Fin D → ℝ) {p : ℝ≥0∞} (hp : p ≠ ∞) :
    MemLp (fun ω => Real.exp (∑ i, v i * evid B A ρ t ω i)) p P := by
  obtain ⟨c, hc⟩ := exists_comb_evid h ρ t v
  have := h.memLp_exp c hp
  simpa only [hc] using this

theorem memLp_exp_zdir (ρ : ℝ) (s : ℝ≥0) (e v : Fin D → ℝ) {p : ℝ≥0∞} (hp : p ≠ ∞) :
    MemLp (fun ω => Real.exp (∑ i, v i * zdir B A ρ s e ω i)) p P := by
  obtain ⟨c, hc⟩ := exists_comb_evid h ρ s v
  have h1 := h.memLp_exp (c ++ dC (fun i => (∑ j, v j * ρ * e j) * e i) 0 s) hp
  have e1 : ∀ ω, lin (Sum.elim B A) (c ++ dC (fun i => (∑ j, v j * ρ * e j) * e i) 0 s) ω =
      ∑ i, v i * zdir B A ρ s e ω i := by
    intro ω
    rw [lin_append, hc, lin_dC]
    simp only [zdir, dB_eq, Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, mul_add,
      Finset.sum_add_distrib]
    congr 1
    have e2 : ∀ i, v i * (ρ * (∑ j, e j * (B j 1 ω - B j s ω)) * e i) =
        (∑ j, e j * (B j 1 ω - B j s ω)) * (v i * ρ * e i) := fun i => by ring
    have e3 : ∀ i, (∑ j, v j * ρ * e j) * e i * (B i 1 ω - B i s ω) =
        (∑ j, v j * ρ * e j) * (e i * (B i 1 ω - B i s ω)) := fun i => by ring
    simp_rw [e2, e3, ← Finset.mul_sum]; ring
  simpa only [e1] using h1

theorem memLp_ch_zdir (ρ : ℝ) (s : ℝ≥0) (e : Fin D → ℝ) (a : ℝ) {p : ℝ≥0∞} (hp : p ≠ ∞) :
    MemLp (fun ω => ch a (zdir B A ρ s e ω)) p P := by
  simp_rw [ch_eq]
  have h1 : MemLp (fun ω => ∑ ε : Fin D → Bool,
      Real.exp (∑ i, a * sg ε i * zdir B A ρ s e ω i)) p P :=
    memLp_finsetSum _ fun ε _ => memLp_exp_zdir h ρ s e (fun i => a * sg ε i) hp
  exact h1.const_mul _

/-- Keeping only the traded increment lowers the mean of the weight. -/
theorem jensen_gain (ρ a : ℝ) {s : ℝ≥0} (hs : s ≤ 1) {e : Fin D → ℝ} (he : ∑ i, e i ^ 2 = 1)
    {G : Ω → ℝ} (hG : Measurable[past (Sum.elim B A) s ⊔
      MeasurableSpace.comap (lin (Sum.elim B A) (dC e 0 s)) inferInstance] G)
    {M : ℝ} (hG0 : ∀ ω, 0 ≤ G ω) (hGM : ∀ ω, G ω ≤ M) :
    ∫ ω, G ω * ch a (zdir B A ρ s e ω) ∂P ≤ ∫ ω, G ω * ch a (evid B A ρ 1 ω) ∂P := by
  have : IsProbabilityMeasure P := h.independent.isProbabilityMeasure
  have hle : past (Sum.elim B A) s ⊔
      MeasurableSpace.comap (lin (Sum.elim B A) (dC e 0 s)) inferInstance ≤ mΩ :=
    sup_le (h.past_le s) (h.measurable_lin _).comap_le
  have hGa : ∀ ω, |G ω| ≤ M := fun ω => by rw [abs_of_nonneg (hG0 ω)]; exact hGM ω
  have hGm := (hG.mono hle le_rfl).aestronglyMeasurable (μ := P)
  have i1 : ∀ v : Fin D → ℝ, Integrable (fun ω => G ω * Real.exp (∑ i, v i * zdir B A ρ s e ω i)) P :=
    fun v => (memLp_bdd_mul hGm hGa (memLp_exp_zdir h ρ s e v ENNReal.ofNat_ne_top)).integrable
      (by norm_num)
  have i2 : ∀ v : Fin D → ℝ, Integrable (fun ω => G ω * Real.exp (∑ i, v i * evid B A ρ 1 ω i)) P :=
    fun v => (memLp_bdd_mul hGm hGa (memLp_exp_evid h ρ 1 v ENNReal.ofNat_ne_top)).integrable
      (by norm_num)
  have mdB : Measurable[past (Sum.elim B A) s ⊔
      MeasurableSpace.comap (lin (Sum.elim B A) (dC e 0 s)) inferInstance] (dB B A s e) :=
    (comap_measurable _).mono le_sup_right le_rfl
  have mz : ∀ i, Measurable[past (Sum.elim B A) s ⊔
      MeasurableSpace.comap (lin (Sum.elim B A) (dC e 0 s)) inferInstance]
      fun ω => zdir B A ρ s e ω i := fun i =>
    (((measurable_pi_apply i).comp (measurable_past_evid (B := B) (A := A) (t := s) (s := s) ρ
      le_rfl)).mono le_sup_left le_rfl).add ((mdB.const_mul ρ).mul_const _)
  have key : ∀ v : Fin D → ℝ, ∫ ω, G ω * Real.exp (∑ i, v i * zdir B A ρ s e ω i) ∂P ≤
      ∫ ω, G ω * Real.exp (∑ i, v i * evid B A ρ 1 ω i) ∂P := by
    intro v
    set d := dC (fun i => ρ * (v i - (∑ j, v j * e j) * e i)) (fun i => √(1 - ρ ^ 2) * v i) s with hd
    have hind := indep_past_dC h e 0 (fun i => ρ * (v i - (∑ j, v j * e j) * e i))
      (fun i => √(1 - ρ ^ 2) * v i) hs (by
        have e1 : ∀ i, e i * (ρ * (v i - (∑ j, v j * e j) * e i)) =
            ρ * (v i * e i) - ρ * (∑ j, v j * e j) * e i ^ 2 := fun i => by ring
        simp_rw [e1, Finset.sum_sub_distrib, ← Finset.mul_sum, he]; simp)
    have m1 : Measurable[past (Sum.elim B A) s ⊔
        MeasurableSpace.comap (lin (Sum.elim B A) (dC e 0 s)) inferInstance]
        fun ω => G ω * Real.exp (∑ i, v i * zdir B A ρ s e ω i) :=
      hG.mul (Real.measurable_exp.comp (Finset.measurable_fun_sum _ fun i _ => (mz i).const_mul _))
    have m2 : Measurable[MeasurableSpace.comap (lin (Sum.elim B A) d) inferInstance]
        fun ω => Real.exp (lin (Sum.elim B A) d ω) :=
      Real.measurable_exp.comp (comap_measurable _)
    have h1 := integral_mul_of_indep hind hle (h.measurable_lin _).comap_le m1 m2
    have h2 : ∀ ω, G ω * Real.exp (∑ i, v i * evid B A ρ 1 ω i) =
        G ω * Real.exp (∑ i, v i * zdir B A ρ s e ω i) * Real.exp (lin (Sum.elim B A) d ω) := by
      intro ω
      rw [dot_evid_one ρ s e v ω, Real.exp_add, mul_assoc]
    simp only [h2]
    rw [h1]
    exact le_mul_of_one_le_right (integral_nonneg fun ω => mul_nonneg (hG0 ω) (Real.exp_pos _).le)
      (one_le_integral_exp h d)
  have ex : ∀ (z : Ω → Fin D → ℝ), (fun ω => G ω * ch a (z ω)) = fun ω => ∑ ε : Fin D → Bool,
      (1 / 2 : ℝ) ^ D * (G ω * Real.exp (∑ i, a * sg ε i * z ω i)) := by
    intro z; funext ω
    rw [ch_eq, ← Finset.mul_sum, ← Finset.mul_sum]
    ring
  rw [ex, ex, integral_finsetSum _ fun ε _ => (i1 _).const_mul _,
    integral_finsetSum _ fun ε _ => (i2 _).const_mul _]
  refine Finset.sum_le_sum fun ε _ => ?_
  rw [integral_const_mul, integral_const_mul]
  exact mul_le_mul_of_nonneg_left (key _) (by positivity)

theorem measurable_Yt {F : Ω → ℝ} {s : ℝ≥0} (e : Fin D → ℝ) :
    Measurable[past (Sum.elim B A) s ⊔
      MeasurableSpace.comap (lin (Sum.elim B A) (dC e 0 s)) inferInstance] (Yt P B A s F e) :=
  measurable_thr.comp (((measurable_cm s F).mono le_sup_left le_rfl).prodMk
    (((comap_measurable _).mono le_sup_right le_rfl).div_const _))

theorem ind_unit (E : Set Ω) (ω : Ω) :
    0 ≤ E.indicator (1 : Ω → ℝ) ω ∧ E.indicator (1 : Ω → ℝ) ω ≤ 1 := by
  by_cases hω : ω ∈ E <;> simp [hω]

theorem measurable_ind {s : ℝ≥0} {E : Set Ω} (hE : MeasurableSet[past (Sum.elim B A) s] E) :
    Measurable[past (Sum.elim B A) s] (E.indicator (1 : Ω → ℝ)) :=
  Measurable.indicator (m := past (Sum.elim B A) s)
    (@measurable_const _ _ _ (past (Sum.elim B A) s) 1) hE

theorem memLp_Yt {F : Ω → ℝ} {s : ℝ≥0} (e : Fin D → ℝ) {p : ℝ≥0∞} :
    MemLp (Yt P B A s F e) p P := by
  have : IsProbabilityMeasure P := h.independent.isProbabilityMeasure
  exact memLp_of_unit ((measurable_Yt h e).mono (sup_le (h.past_le s) (h.measurable_lin _).comap_le)
    le_rfl).aestronglyMeasurable (Eventually.of_forall fun ω => thr_unit _ _)

theorem memLp_ind_mul {s : ℝ≥0} {E : Set Ω} (hE : MeasurableSet[past (Sum.elim B A) s] E)
    {X : Ω → ℝ} (hX : MemLp X 2 P) : MemLp (fun ω => E.indicator (1 : Ω → ℝ) ω * X ω) 2 P :=
  memLp_bdd_mul (C := 1) ((measurable_ind h hE).mono (h.past_le s) le_rfl).aestronglyMeasurable
    (fun ω => by rw [abs_of_nonneg (ind_unit h E ω).1]; exact (ind_unit h E ω).2) hX

/-- A payoff that is optimal for the weight gains at least as much as the threshold payoff started
from any other payoff. -/
theorem optimal_gain {F F₁ ℓ : Ω → ℝ} (hℓ : MemLp ℓ 2 P)
    (hopt : ∀ F', IsBrownianPayoff P B A α F' → ∫ ω, F' ω * ℓ ω ∂P ≤ ∫ ω, F ω * ℓ ω ∂P)
    (hF₁ : IsBrownianPayoff P B A α F₁) {s : ℝ≥0} (hs : s < 1) {e : Fin D → ℝ}
    (he : ∑ i, e i ^ 2 = 1) {E : Set Ω} (hE : MeasurableSet[past (Sum.elim B A) s] E) :
    ∫ ω, E.indicator 1 ω * Yt P B A s F₁ e ω * ℓ ω ∂P ≤
      ∫ ω, F ω * ℓ ω ∂P - ∫ ω, F₁ ω * ℓ ω ∂P + ∫ ω, E.indicator 1 ω * F₁ ω * ℓ ω ∂P := by
  have h1 := hopt _ (splice_thr h hF₁ hs he hE)
  have hF2 : MemLp F₁ 2 P := hF₁.memLp h
  have j1 := integrable_mul' hF2 hℓ
  have j2 := integrable_mul' (memLp_ind_mul h hE (memLp_Yt h (F := F₁) (s := s) e)) hℓ
  have j3 := integrable_mul' (memLp_ind_mul h hE hF2) hℓ
  have e1 : (fun ω => (F₁ ω + E.indicator (1 : Ω → ℝ) ω * (Yt P B A s F₁ e ω - F₁ ω)) *
      ℓ ω) = fun ω => (F₁ ω * ℓ ω + E.indicator (1 : Ω → ℝ) ω * Yt P B A s F₁ e ω * ℓ ω) -
        E.indicator (1 : Ω → ℝ) ω * F₁ ω * ℓ ω := by ext ω; ring
  have j4 : Integrable (fun ω => F₁ ω * ℓ ω +
        E.indicator (1 : Ω → ℝ) ω * Yt P B A s F₁ e ω * ℓ ω) P := j1.add j2
  rw [e1, integral_sub j4 j3, integral_add j1 j2] at h1
  linarith

/-- The threshold payoff on an event of the past, against the weight at the point that keeps only
the traded increment. -/
theorem threshold_gain (ρ a : ℝ) (F : Ω → ℝ) {s : ℝ≥0} (hs : s ≤ 1) {e : Fin D → ℝ}
    (he : ∑ i, e i ^ 2 = 1) {E : Set Ω} (hE : MeasurableSet[past (Sum.elim B A) s] E) :
    ∫ ω, E.indicator 1 ω * Yt P B A s F e ω * ch a (zdir B A ρ s e ω) ∂P ≤
      ∫ ω, E.indicator 1 ω * Yt P B A s F e ω * ch a (evid B A ρ 1 ω) ∂P := by
  have hY : ∀ ω, 0 ≤ Yt P B A s F e ω ∧ Yt P B A s F e ω ≤ 1 := fun ω => thr_unit _ _
  exact jensen_gain h ρ a hs he (((measurable_ind h hE).mono le_sup_left le_rfl).mul
    (measurable_Yt h e)) (M := 1) (fun ω => mul_nonneg (ind_unit h E ω).1 (hY ω).1)
    (fun ω => (mul_le_mul (ind_unit h E ω).2 (hY ω).2 (hY ω).1 zero_le_one).trans (mul_one _).le)

end MartingalePowerUnknownTickSizesSynthesis
