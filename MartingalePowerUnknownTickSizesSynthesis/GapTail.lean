/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module


public import MartingalePowerUnknownTickSizesSynthesis.GapCalc

/-!
# Tails of the late increment of `B` on events of the past
-/

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace MartingalePowerUnknownTickSizesSynthesis

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

theorem gaussianPDFReal_ge {x z : ℝ} (hx : 0 ≤ x) (h1 : x ≤ z) (h2 : z ≤ x + 1) :
    Real.exp (-(x + 1) ^ 2 / 2) / 3 ≤ gaussianPDFReal 0 1 z := by
  rw [gaussianPDFReal]
  have h3 : √(2 * Real.pi * (1 : ℝ≥0)) ≤ 3 := by
    rw [Real.sqrt_le_left (by norm_num)]
    have := Real.pi_le_four
    push_cast; linarith
  have h4 : 0 < √(2 * Real.pi * (1 : ℝ≥0)) := Real.sqrt_pos.2 (by
    have := Real.pi_pos; push_cast; positivity)
  have h5 : Real.exp (-(x + 1) ^ 2 / 2) ≤ Real.exp (-(z - 0) ^ 2 / (2 * (1 : ℝ≥0))) := by
    rw [Real.exp_le_exp]
    push_cast
    have : z ^ 2 ≤ (x + 1) ^ 2 := pow_le_pow_left₀ (hx.trans h1) h2 2
    rw [sub_zero, mul_one]; linarith
  calc Real.exp (-(x + 1) ^ 2 / 2) / 3 = 3⁻¹ * Real.exp (-(x + 1) ^ 2 / 2) := by ring
    _ ≤ (√(2 * Real.pi * (1 : ℝ≥0)))⁻¹ * Real.exp (-(z - 0) ^ 2 / (2 * (1 : ℝ≥0))) := by gcongr

/-- A lower bound for the normal tail. -/
theorem tail_ge {x : ℝ} (hx : 0 ≤ x) : Real.exp (-(x + 1) ^ 2 / 2) / 3 ≤ 1 - Phi x := by
  have h1 : ENNReal.ofReal (Real.exp (-(x + 1) ^ 2 / 2) / 3) ≤ γ (Set.Icc x (x + 1)) := by
    rw [gaussianReal_apply _ one_ne_zero]
    calc ENNReal.ofReal (Real.exp (-(x + 1) ^ 2 / 2) / 3) =
          ∫⁻ _ in Set.Icc x (x + 1), ENNReal.ofReal (Real.exp (-(x + 1) ^ 2 / 2) / 3) := by
          rw [setLIntegral_const, Real.volume_Icc]; simp
      _ ≤ _ := setLIntegral_mono' measurableSet_Icc fun z hz =>
          ENNReal.ofReal_le_ofReal (gaussianPDFReal_ge hx hz.1 hz.2)
  have h2 : γ (Set.Icc x (x + 1)) ≤ γ (Set.Ici x) := measure_mono Set.Icc_subset_Ici_self
  have h3 : γ (Set.Ici x) = γ (Set.Ioi x) := by
    have : NullSingletonClass γ := nullSingletonClass_gaussianReal one_ne_zero
    exact measure_congr Ioi_ae_eq_Ici.symm
  rw [← real_Ioi, measureReal_def]
  rw [h3] at h2
  exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).1 (h1.trans h2)

variable {D : ℕ}

/-- A finite set of unit vectors that nearly attains every norm. -/
theorem exists_net {δ : ℝ} (hδ : 0 < δ) : ∃ N : Finset (Fin D → ℝ), (∀ e ∈ N, ∑ i, e i ^ 2 = 1) ∧
    ∀ v : Fin D → ℝ, v ≠ 0 → ∃ e ∈ N, (1 - δ) * √(∑ i, v i ^ 2) < ∑ i, e i * v i := by
  classical
  have hS : IsCompact {x : Fin D → ℝ | ∑ i, x i ^ 2 = 1} :=
    isCompact_ball1.of_isClosed_subset (isClosed_eq (by fun_prop) continuous_const)
      fun x hx => le_of_eq hx
  obtain ⟨t, ht, hcov⟩ := hS.elim_nhds_subcover (fun e => {v | 1 - δ < ∑ i, e i * v i})
    (fun e he => IsOpen.mem_nhds (isOpen_lt continuous_const (by fun_prop)) (by
      have h1 : ∑ i, e i * e i = 1 := by
        rw [← he]; exact Finset.sum_congr rfl fun i _ => (sq _).symm
      simp only [Set.mem_ofPred_eq, h1]; linarith))
  refine ⟨t, ht, fun v hv => ?_⟩
  have hpos : 0 < ∑ i, v i ^ 2 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hv
    exact lt_of_lt_of_le (by have : v i ≠ 0 := hi
                             positivity)
      (Finset.single_le_sum (fun j _ => sq_nonneg (v j)) (Finset.mem_univ i))
  set n := √(∑ i, v i ^ 2) with hn
  have hn0 : 0 < n := Real.sqrt_pos.2 hpos
  have hu : (fun i => v i / n) ∈ {x : Fin D → ℝ | ∑ i, x i ^ 2 = 1} := by
    simp only [Set.mem_ofPred_eq, div_pow]
    rw [hn, Real.sq_sqrt hpos.le, ← Finset.sum_div, div_self hpos.ne']
  obtain ⟨e, he, h1⟩ := Set.mem_iUnion₂.1 (hcov hu)
  refine ⟨e, he, ?_⟩
  simp only [Set.mem_ofPred_eq] at h1
  have h2 : ∑ i, e i * (v i / n) = (∑ i, e i * v i) / n := by
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun i _ => by ring
  rwa [h2, lt_div_iff₀ hn0] at h1

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {B A : Fin D → ℝ≥0 → Ω → ℝ}
  {α : ℝ}

/-- The scaled `ℓ¹` norm of the increment of `B` over `[s, 1]`. -/
def b1 (B : Fin D → ℝ≥0 → Ω → ℝ) (s : ℝ≥0) (ω : Ω) : ℝ :=
  (∑ i, |B i 1 ω - B i s ω|) / √(1 - (s : ℝ))

theorem exp_b1_le {M : ℝ} (s : ℝ≥0) (ω : Ω) : Real.exp (M * b1 B s ω) ≤
    ∑ ε : Fin D → Bool, Real.exp (lin (Sum.elim B A)
      (dC (fun i => M / √(1 - (s : ℝ)) * sg ε i) 0 s) ω) := by
  classical
  let ε₀ : Fin D → Bool := fun i => decide (0 ≤ B i 1 ω - B i s ω)
  refine le_trans (le_of_eq ?_) (Finset.single_le_sum (f := fun ε : Fin D → Bool =>
    Real.exp (lin (Sum.elim B A) (dC (fun i => M / √(1 - (s : ℝ)) * sg ε i) 0 s) ω))
    (fun ε _ => (Real.exp_pos _).le) (Finset.mem_univ ε₀))
  simp only [lin_dC, Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
  congr 1
  rw [b1, mul_div_assoc', Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  have : |B i 1 ω - B i s ω| = sg ε₀ i * (B i 1 ω - B i s ω) := by
    simp only [sg, sgn, ε₀, decide_eq_true_eq]
    split_ifs with h
    · rw [abs_of_nonneg h, one_mul]
    · rw [abs_of_neg (not_le.1 h)]; ring
  rw [this]; ring

variable (h : IsBrownianFamily (Sum.elim B A) P)
include h

theorem measurable_b1 (s : ℝ≥0) : Measurable (b1 B s) := by
  unfold b1
  refine Measurable.div_const (Finset.measurable_fun_sum _ fun i _ => ?_) _
  exact ((h.measurable (Sum.inl i) 1).sub (h.measurable (Sum.inl i) s)).norm

/-- The exponential moment of a linear form of the increment, on an event of the past. -/
theorem integral_ind_exp {s : ℝ≥0} (hs : s ≤ 1) {E : Set Ω}
    (hE : MeasurableSet[past (Sum.elim B A) s] E) (p : Fin D → ℝ) :
    ∫ ω, E.indicator 1 ω * Real.exp (lin (Sum.elim B A) (dC p 0 s) ω) ∂P =
      P.real E * Real.exp ((∑ i, p i ^ 2) * (1 - (s : ℝ)) / 2) := by
  have h1 := integral_mul_of_indep (h.indep_past_fut s) (h.past_le s) (h.fut_le _ _)
    (measurable_ind h hE) (Real.measurable_exp.comp (measurable_fut_dC (B := B) (A := A) p 0 hs))
  have h2 : ∫ ω, E.indicator (1 : Ω → ℝ) ω ∂P = P.real E := by
    rw [integral_indicator_one (h.past_le s _ hE)]
  have h3 := integral_exp_lin h (dC p 0 s)
  rw [covC_dC _ _ _ _ hs] at h3
  simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero] at h3
  rw [h2] at h1
  refine h1.trans ?_
  simp only [Function.comp_apply]
  rw [h3]
  simp only [sq]

theorem integrable_ind_exp {s : ℝ≥0} {E : Set Ω}
    (hE : MeasurableSet[past (Sum.elim B A) s] E) (c : Comb (Fin D ⊕ Fin D)) :
    Integrable (fun ω => E.indicator 1 ω * Real.exp (lin (Sum.elim B A) c ω)) P := by
  have : IsProbabilityMeasure P := h.independent.isProbabilityMeasure
  exact (memLp_ind_mul h hE (h.memLp_exp c ENNReal.ofNat_ne_top)).integrable (by norm_num)

theorem memLp_exp_b1 (M : ℝ) (s : ℝ≥0) {p : ℝ≥0∞} (hp : p ≠ ∞) :
    MemLp (fun ω => Real.exp (M * b1 B s ω)) p P := by
  have h1 : MemLp (fun ω => ∑ ε : Fin D → Bool, Real.exp (lin (Sum.elim B A)
      (dC (fun i => M / √(1 - (s : ℝ)) * sg ε i) 0 s) ω)) p P :=
    memLp_finsetSum _ fun ε _ => h.memLp_exp _ hp
  refine h1.mono (Real.measurable_exp.comp ((measurable_b1 h s).const_mul M)).aestronglyMeasurable
    (Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, Real.abs_exp]
  exact (exp_b1_le s ω).trans (le_abs_self _)

/-- Exponential moments of the scaled increment on an event of the past. -/
theorem integral_exp_b1_le (M : ℝ) {s : ℝ≥0} (hs : s < 1) {E : Set Ω}
    (hE : MeasurableSet[past (Sum.elim B A) s] E) :
    ∫ ω, E.indicator 1 ω * Real.exp (M * b1 B s ω) ∂P ≤
      P.real E * (2 ^ D * Real.exp (M ^ 2 * D / 2)) := by
  have hr := one_sub_pos hs
  have h1 : ∫ ω, E.indicator 1 ω * Real.exp (M * b1 B s ω) ∂P ≤
      ∫ ω, ∑ ε : Fin D → Bool, E.indicator 1 ω * Real.exp (lin (Sum.elim B A)
        (dC (fun i => M / √(1 - (s : ℝ)) * sg ε i) 0 s) ω) ∂P := by
    have : IsProbabilityMeasure P := h.independent.isProbabilityMeasure
    refine integral_mono ((memLp_ind_mul h hE (memLp_exp_b1 h M s ENNReal.ofNat_ne_top)).integrable
      (by norm_num)) (integrable_finsetSum _ fun ε _ => integrable_ind_exp h hE _) fun ω => ?_
    simp only
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (exp_b1_le s ω) (ind_unit h E ω).1
  refine h1.trans (le_of_eq ?_)
  rw [integral_finsetSum _ fun ε _ => integrable_ind_exp h hE _]
  simp_rw [integral_ind_exp h hs.le hE]
  have e : ∀ ε : Fin D → Bool, (∑ i, (M / √(1 - (s : ℝ)) * sg ε i) ^ 2) * (1 - (s : ℝ)) =
      M ^ 2 * D := by
    intro ε
    rw [sum_sg_sq, div_pow, Real.sq_sqrt hr.le]; field_simp
  simp_rw [e]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
    nsmul_eq_mul]
  push_cast; ring

/-- The part of the increment beyond the radius `x` in one of finitely many directions. -/
theorem tail_moment_le {N : Finset (Fin D → ℝ)} (hN : ∀ e ∈ N, ∑ i, e i ^ 2 = 1) {M : ℝ}
    (hM : 0 ≤ M) {s : ℝ≥0} (hs : s < 1) {E T : Set Ω}
    (hE : MeasurableSet[past (Sum.elim B A) s] E) (hT : MeasurableSet T) {x : ℝ} (hx : 0 ≤ x)
    (hTx : ∀ ω ∈ T, ∃ e ∈ N, x ≤ dB B A s e ω / √(1 - (s : ℝ))) :
    ∫ ω, E.indicator 1 ω * (T.indicator 1 ω * Real.exp (M * b1 B s ω)) ∂P ≤
      P.real E * ((N.card * 2 ^ D * Real.exp (M ^ 2 * D / 2)) *
        Real.exp (M * D * x - x ^ 2 / 2)) := by
  have : IsProbabilityMeasure P := h.independent.isProbabilityMeasure
  have hr := one_sub_pos hs
  set r := √(1 - (s : ℝ)) with hrd
  have hr0 : 0 < r := Real.sqrt_pos.2 hr
  let c : (Fin D → ℝ) → (Fin D → Bool) → Comb (Fin D ⊕ Fin D) := fun e ε =>
    dC (fun i => M / r * sg ε i + x / r * e i) 0 s
  have hc : ∀ e ε ω, lin (Sum.elim B A) (c e ε) ω =
      lin (Sum.elim B A) (dC (fun i => M / r * sg ε i) 0 s) ω + x * (dB B A s e ω / r) := by
    intro e ε ω
    simp only [c, dB, lin_dC, Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
    rw [Finset.sum_div, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have h1 : ∫ ω, E.indicator 1 ω * (T.indicator 1 ω * Real.exp (M * b1 B s ω)) ∂P ≤
      ∫ ω, ∑ e ∈ N, ∑ ε : Fin D → Bool, Real.exp (-x ^ 2) * (E.indicator 1 ω *
        Real.exp (lin (Sum.elim B A) (c e ε) ω)) ∂P := by
    have i1 : MemLp (fun ω => T.indicator (1 : Ω → ℝ) ω * Real.exp (M * b1 B s ω)) 2 P :=
      memLp_bdd_mul (C := 1) (measurable_one.indicator hT).aestronglyMeasurable (fun ω => by
        by_cases hω : ω ∈ T <;> simp [hω]) (memLp_exp_b1 h M s ENNReal.ofNat_ne_top)
    refine integral_mono ((memLp_ind_mul h hE i1).integrable (by norm_num))
      (integrable_finsetSum _ fun e _ => integrable_finsetSum _ fun ε _ =>
        (integrable_ind_exp h hE _).const_mul _) fun ω => ?_
    have hnn : ∀ e ∈ N, 0 ≤ ∑ ε : Fin D → Bool, Real.exp (-x ^ 2) * (E.indicator 1 ω *
        Real.exp (lin (Sum.elim B A) (c e ε) ω)) := fun e _ => Finset.sum_nonneg fun ε _ =>
      mul_nonneg (Real.exp_pos _).le (mul_nonneg (ind_unit h E ω).1 (Real.exp_pos _).le)
    by_cases hω : ω ∈ T
    · obtain ⟨e, he, hxe⟩ := hTx ω hω
      refine le_trans ?_ (Finset.single_le_sum hnn he)
      simp only [Set.indicator_of_mem hω, Pi.one_apply, one_mul]
      have h2 : ∀ ε : Fin D → Bool, Real.exp (-x ^ 2) * (E.indicator 1 ω *
          Real.exp (lin (Sum.elim B A) (c e ε) ω)) = E.indicator 1 ω *
          (Real.exp (lin (Sum.elim B A) (dC (fun i => M / r * sg ε i) 0 s) ω) *
            Real.exp (x * (dB B A s e ω / r) - x ^ 2)) := by
        intro ε
        rw [hc, Real.exp_add, Real.exp_sub, Real.exp_neg]; ring
      simp_rw [h2]
      rw [← Finset.mul_sum, ← Finset.sum_mul]
      refine mul_le_mul_of_nonneg_left ?_ (ind_unit h E ω).1
      have h3 : 1 ≤ Real.exp (x * (dB B A s e ω / r) - x ^ 2) := by
        rw [Real.one_le_exp_iff]; nlinarith
      calc Real.exp (M * b1 B s ω) ≤ _ := exp_b1_le (A := A) s ω
        _ ≤ _ := le_mul_of_one_le_right (Finset.sum_nonneg fun ε _ => (Real.exp_pos _).le) h3
    · simp only [Set.indicator_of_notMem hω, zero_mul, mul_zero]
      exact Finset.sum_nonneg hnn
  refine h1.trans ?_
  rw [integral_finsetSum _ fun e _ => integrable_finsetSum _ fun ε _ =>
    (integrable_ind_exp h hE _).const_mul _]
  simp_rw [integral_finsetSum _ fun ε _ => (integrable_ind_exp h hE _).const_mul _,
    integral_const_mul, c, integral_ind_exp h hs.le hE]
  have h4 : ∀ e ∈ N, ∀ ε : Fin D → Bool, Real.exp (-x ^ 2) * (P.real E *
      Real.exp ((∑ i, (M / r * sg ε i + x / r * e i) ^ 2) * (1 - (s : ℝ)) / 2)) ≤
      P.real E * (Real.exp (M ^ 2 * D / 2) * Real.exp (M * D * x - x ^ 2 / 2)) := by
    intro e he ε
    have hrr : r ^ 2 = 1 - (s : ℝ) := Real.sq_sqrt hr.le
    have h5 : (∑ i, (M / r * sg ε i + x / r * e i) ^ 2) * (1 - (s : ℝ)) =
        M ^ 2 * D + 2 * M * x * ∑ i, sg ε i * e i + x ^ 2 := by
      have e1 : ∀ i, (M / r * sg ε i + x / r * e i) ^ 2 =
          (M ^ 2 * sg ε i ^ 2 + 2 * M * x * (sg ε i * e i) + x ^ 2 * e i ^ 2) / r ^ 2 := by
        intro i; field_simp; ring
      simp_rw [e1]
      rw [← Finset.sum_div, ← hrr, div_mul_cancel₀ _ (pow_pos hr0 2).ne', Finset.sum_add_distrib,
        Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, hN e he]
      simp only [sg_sq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    have h6 : ∑ i, sg ε i * e i ≤ D := by
      have : ∀ i ∈ (Finset.univ : Finset (Fin D)), sg ε i * e i ≤ 1 := by
        intro i _
        refine (le_abs_self _).trans ?_
        rw [abs_mul, abs_sg, one_mul, abs_le_one_iff_mul_self_le_one, ← sq, ← hN e he]
        exact Finset.single_le_sum (fun j _ => sq_nonneg (e j)) (Finset.mem_univ i)
      simpa using Finset.sum_le_card_nsmul _ _ _ this
    rw [h5, mul_left_comm, ← Real.exp_add, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) measureReal_nonneg
    have h7 : 0 ≤ M * x := mul_nonneg hM hx
    nlinarith
  refine (Finset.sum_le_sum fun e he => Finset.sum_le_sum fun ε _ => h4 e he ε).trans
    (le_of_eq ?_)
  rw [Finset.sum_const, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul]
  push_cast; ring

end MartingalePowerUnknownTickSizesSynthesis
