/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module


public import MartingalePowerUnknownTickSizesSynthesis.Late

/-!
# Moves of the weight after a late time
-/

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace MartingalePowerUnknownTickSizesSynthesis

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

variable {D : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {B A : Fin D → ℝ≥0 → Ω → ℝ}
  {α : ℝ}

theorem one_sub_pos {s : ℝ≥0} (hs : s < 1) : 0 < 1 - (s : ℝ) := by
  have : (s : ℝ) < 1 := by exact_mod_cast hs
  linarith

theorem one_sub_nonneg {s : ℝ≥0} (hs : s ≤ 1) : 0 ≤ 1 - (s : ℝ) := by
  have : (s : ℝ) ≤ 1 := by exact_mod_cast hs
  linarith

theorem one_sub_le_one (s : ℝ≥0) : 1 - (s : ℝ) ≤ 1 := sub_le_self _ s.2

/-- The increment of `v · Z` over `[s, 1]`. -/
def mvC (ρ : ℝ) (v : Fin D → ℝ) (s : ℝ≥0) : Comb (Fin D ⊕ Fin D) :=
  dC (fun i => ρ * v i) (fun i => √(1 - ρ ^ 2) * v i) s

theorem covC_mvC {ρ : ℝ} (hρ : ρ ^ 2 ≤ 1) (v : Fin D → ℝ) {s : ℝ≥0} (hs : s ≤ 1) :
    covC (mvC ρ v s) (mvC ρ v s) = (∑ i, v i ^ 2) * (1 - (s : ℝ)) := by
  rw [mvC, covC_dC _ _ _ _ hs, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have := Real.sq_sqrt (show 0 ≤ 1 - ρ ^ 2 by linarith)
  calc _ = (ρ ^ 2 + √(1 - ρ ^ 2) ^ 2) * v i ^ 2 := by ring
    _ = _ := by rw [this]; ring

theorem exp_evid_one (ρ : ℝ) (s : ℝ≥0) (v : Fin D → ℝ) (ω : Ω) :
    Real.exp (∑ i, v i * evid B A ρ 1 ω i) =
      Real.exp (∑ i, v i * evid B A ρ s ω i) * Real.exp (lin (Sum.elim B A) (mvC ρ v s) ω) := by
  rw [← Real.exp_add, mvC, lin_dC, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [evid_one ρ s]; ring

variable (h : IsBrownianFamily (Sum.elim B A) P)
include h

theorem measurable_exp_evid (ρ : ℝ) (s : ℝ≥0) (v : Fin D → ℝ) :
    Measurable[past (Sum.elim B A) s] fun ω => Real.exp (∑ i, v i * evid B A ρ s ω i) :=
  Real.measurable_exp.comp (Finset.measurable_fun_sum _ fun i _ => ((measurable_pi_apply i).comp
    (measurable_past_evid (B := B) (A := A) (t := s) (s := s) ρ le_rfl)).const_mul _)

/-- The conditional mean of an exponential of the evidence. -/
theorem integral_mul_exp_evid {ρ : ℝ} (hρ : ρ ^ 2 ≤ 1) (v : Fin D → ℝ) {s : ℝ≥0} (hs : s ≤ 1)
    {H : Ω → ℝ} (hH : Measurable[past (Sum.elim B A) s] H) :
    ∫ ω, H ω * Real.exp (∑ i, v i * evid B A ρ 1 ω i) ∂P =
      (∫ ω, H ω * Real.exp (∑ i, v i * evid B A ρ s ω i) ∂P) *
        Real.exp ((∑ i, v i ^ 2) * (1 - (s : ℝ)) / 2) := by
  have h1 := integral_mul_of_indep (h.indep_past_fut s) (h.past_le s) (h.fut_le _ _)
    (hH.mul (measurable_exp_evid h ρ s v))
    (Real.measurable_exp.comp (measurable_fut_dC (B := B) (A := A)
      (fun i => ρ * v i) (fun i => √(1 - ρ ^ 2) * v i) hs))
  have h2 := integral_exp_lin h (mvC ρ v s)
  rw [covC_mvC hρ v hs] at h2
  rw [← h2]
  refine Eq.trans ?_ h1
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  simp only [Pi.mul_apply, Function.comp_apply]
  rw [exp_evid_one ρ s, mul_assoc]; rfl

theorem integral_exp_evid_le {ρ : ℝ} (hρ : ρ ^ 2 ≤ 1) (v : Fin D → ℝ) {s : ℝ≥0} (hs : s ≤ 1) :
    ∫ ω, Real.exp (∑ i, v i * evid B A ρ s ω i) ∂P ≤ Real.exp ((∑ i, v i ^ 2) / 2) := by
  obtain ⟨c, hc⟩ := exists_comb_evid h ρ s v
  have h1 := integral_exp_lin h c
  simp only [hc] at h1
  have h2 := h.integral_lin_mul c c
  -- compare with the evidence at time one
  have h3 := integral_mul_exp_evid h hρ v hs (H := fun _ => 1) measurable_const
  simp only [one_mul] at h3
  have h4 : 1 ≤ Real.exp ((∑ i, v i ^ 2) * (1 - (s : ℝ)) / 2) :=
    Real.one_le_exp (div_nonneg (mul_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg _)
      (one_sub_nonneg hs)) (by norm_num))
  have h5 := integral_mul_exp_evid h hρ v (s := 0) zero_le_one (H := fun _ => 1) measurable_const
  have h6 : ∀ᵐ ω ∂P, ∀ i, B i 0 ω = 0 ∧ A i 0 ω = 0 := by
    rw [ae_all_iff]; intro i
    have k : ∀ j : Fin D ⊕ Fin D, (Sum.elim B A) j 0 =ᵐ[P] 0 := fun j => by
      have k1 : nrm P (lin (Sum.elim B A) [(1, j, 0)]) = 0 := by
        rw [h.nrm_lin]; simp [covC]
      have k2 : ∫ ω, lin (Sum.elim B A) [(1, j, 0)] ω ^ 2 ∂P = 0 := by rw [← nrm_sq, k1]; simp
      have k3 := (integral_eq_zero_iff_of_nonneg (fun ω => sq_nonneg _)
        (h.memLp [(1, j, 0)] ENNReal.ofNat_ne_top).integrable_sq).1 k2
      filter_upwards [k3] with ω hω
      simpa using hω
    filter_upwards [k (Sum.inl i), k (Sum.inr i)] with ω h1 h2 using ⟨h1, h2⟩
  have : IsProbabilityMeasure P := h.independent.isProbabilityMeasure
  have h7 : ∫ ω, Real.exp (∑ i, v i * evid B A ρ 0 ω i) ∂P = 1 := by
    have : (fun ω => Real.exp (∑ i, v i * evid B A ρ 0 ω i)) =ᵐ[P] fun _ => 1 := by
      filter_upwards [h6] with ω hω
      simp [evid, (hω _).1, (hω _).2]
    rw [integral_congr_ae this]; simp
  simp only [one_mul] at h5
  rw [h7, one_mul, h3] at h5
  simp only [NNReal.coe_zero, sub_zero, mul_one] at h5
  rw [← h5]
  exact le_mul_of_one_le_right (integral_nonneg fun ω => (Real.exp_pos _).le) h4

/-- The mean-square move of an exponential of the evidence. -/
theorem nrm_exp_evid_sub_le {ρ : ℝ} (hρ : ρ ^ 2 ≤ 1) (v : Fin D → ℝ) {s : ℝ≥0} (hs : s ≤ 1) :
    nrm P (fun ω => Real.exp (∑ i, v i * evid B A ρ 1 ω i) -
      Real.exp (∑ i, v i * evid B A ρ s ω i)) ≤
      (Real.exp (2 * ∑ i, v i ^ 2) * √(2 * ∑ i, v i ^ 2)) * √(1 - (s : ℝ)) := by
  have : IsProbabilityMeasure P := h.independent.isProbabilityMeasure
  set q := ∑ i, v i ^ 2 with hq
  have hq0 : 0 ≤ q := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hr0 := one_sub_nonneg hs
  have hr1 := one_sub_le_one s
  set r := 1 - (s : ℝ) with hr
  set d := mvC ρ v s with hd
  have m1 := measurable_exp_evid h ρ s v
  have h1 := integral_mul_of_indep (h.indep_past_fut s) (h.past_le s) (h.fut_le _ _)
    (m1.pow_const 2) (((Real.measurable_exp.comp (measurable_fut_dC (B := B) (A := A)
      (fun i => ρ * v i) (fun i => √(1 - ρ ^ 2) * v i) hs)).sub_const 1).pow_const 2)
  have h2 : ∫ ω, (Real.exp (lin (Sum.elim B A) d ω) - 1) ^ 2 ∂P ≤ 2 * q * r * Real.exp (2 * q) := by
    have e1 : ∀ ω, (Real.exp (lin (Sum.elim B A) d ω) - 1) ^ 2 =
        (Real.exp (lin (Sum.elim B A) (d ++ d) ω) - 2 * Real.exp (lin (Sum.elim B A) d ω)) + 1 := by
      intro ω; rw [lin_append, Real.exp_add]; ring
    have i1 := integrable_exp_lin h (d ++ d)
    have i2 := (integrable_exp_lin h d).const_mul 2
    have i3 : Integrable (fun ω => Real.exp (lin (Sum.elim B A) (d ++ d) ω) -
      2 * Real.exp (lin (Sum.elim B A) d ω)) P := i1.sub i2
    simp only [e1]
    rw [integral_add i3 (integrable_const _), integral_sub i1 i2, integral_const_mul,
      integral_exp_lin h]
    have h3 := one_le_integral_exp h d
    have h4 : covC (d ++ d) (d ++ d) / 2 = 2 * q * r := by
      rw [covC_append_left, covC_append_right, hd, covC_mvC hρ v hs]; ring
    have h5 : Real.exp (2 * q * r) - 1 ≤ 2 * q * r * Real.exp (2 * q) := by
      have h6 := Real.add_one_le_exp (-(2 * q * r))
      have h7 : Real.exp (2 * q * r) * Real.exp (-(2 * q * r)) = 1 := by
        rw [← Real.exp_add]; simp
      have h8 : Real.exp (2 * q * r) ≤ Real.exp (2 * q) :=
        Real.exp_le_exp.2 (mul_le_of_le_one_right (by positivity) hr1)
      have h9 := Real.exp_pos (2 * q * r)
      have h10 : 0 ≤ 2 * q * r := by positivity
      nlinarith
    simp only [integral_const, probReal_univ, one_smul]
    rw [h4]; linarith
  have h3 : ∫ ω, Real.exp (∑ i, v i * evid B A ρ s ω i) ^ 2 ∂P ≤ Real.exp (2 * q) := by
    have h4 := integral_exp_evid_le h hρ (fun i => 2 * v i) hs
    have e1 : ∀ ω, Real.exp (∑ i, 2 * v i * evid B A ρ s ω i) =
        Real.exp (∑ i, v i * evid B A ρ s ω i) ^ 2 := by
      intro ω
      rw [← Real.exp_nat_mul, Finset.mul_sum]; push_cast; simp only [mul_assoc]
    simp only [e1] at h4
    refine h4.trans (Real.exp_le_exp.2 (le_of_eq ?_))
    simp only [mul_pow, ← Finset.mul_sum]; rw [hq]; ring
  have e : ∫ ω, (Real.exp (∑ i, v i * evid B A ρ 1 ω i) -
      Real.exp (∑ i, v i * evid B A ρ s ω i)) ^ 2 ∂P =
      (∫ ω, Real.exp (∑ i, v i * evid B A ρ s ω i) ^ 2 ∂P) *
        ∫ ω, (Real.exp (lin (Sum.elim B A) d ω) - 1) ^ 2 ∂P := by
    refine Eq.trans ?_ h1
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    simp only [Function.comp_apply]
    rw [exp_evid_one ρ s, mvC]; ring
  have h4 : ∫ ω, (Real.exp (∑ i, v i * evid B A ρ 1 ω i) -
      Real.exp (∑ i, v i * evid B A ρ s ω i)) ^ 2 ∂P ≤
      Real.exp (2 * q) * (2 * q * r * Real.exp (2 * q)) := by
    rw [e]
    exact mul_le_mul h3 h2 (integral_nonneg fun _ => sq_nonneg _) (Real.exp_pos _).le
  refine (Real.sqrt_le_sqrt h4).trans (le_of_eq ?_)
  rw [show Real.exp (2 * q) * (2 * q * r * Real.exp (2 * q)) =
    Real.exp (2 * q) ^ 2 * (2 * q * r) by ring, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (Real.exp_pos _).le, Real.sqrt_mul (by positivity), mul_assoc]

/-- The constant that bounds the moves of the weight with amplitude at most `b`. -/
def mvK (D : ℕ) (b : ℝ) : ℝ := Real.exp (2 * (D * b ^ 2)) * √(2 * (D * b ^ 2)) +
  D * b ^ 2 * Real.exp (D * b ^ 2)

omit h in
theorem sum_sg_sq (a : ℝ) (ε : Fin D → Bool) : ∑ i, (a * sg ε i) ^ 2 = D * a ^ 2 := by
  simp only [mul_pow, sg_sq, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]

omit h in
theorem card_signs : (1 / 2 : ℝ) ^ D * ((Finset.univ : Finset (Fin D → Bool)).card : ℝ) = 1 := by
  rw [Finset.card_univ, Fintype.card_fun]; simp [← mul_pow]

theorem nrm_ch_sub_le {ρ : ℝ} (hρ : ρ ^ 2 ≤ 1) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) {s : ℝ≥0}
    (hs : s ≤ 1) : nrm P (fun ω => ch a (evid B A ρ 1 ω) - ch a (evid B A ρ s ω)) ≤
      mvK D b * √(1 - (s : ℝ)) := by
  have e : (fun ω => ch a (evid B A ρ 1 ω) - ch a (evid B A ρ s ω)) = fun ω => (1 / 2 : ℝ) ^ D *
      ∑ ε : Fin D → Bool, (Real.exp (∑ i, a * sg ε i * evid B A ρ 1 ω i) -
        Real.exp (∑ i, a * sg ε i * evid B A ρ s ω i)) := by
    ext ω; rw [ch_eq, ch_eq, Finset.sum_sub_distrib]; ring
  have hD : (0 : ℝ) ≤ D := Nat.cast_nonneg D
  have h1 : ∀ ε : Fin D → Bool, nrm P (fun ω => Real.exp (∑ i, a * sg ε i * evid B A ρ 1 ω i) -
      Real.exp (∑ i, a * sg ε i * evid B A ρ s ω i)) ≤ mvK D b * √(1 - (s : ℝ)) := by
    intro ε
    refine (nrm_exp_evid_sub_le h hρ (fun i => a * sg ε i) hs).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
    rw [sum_sg_sq]
    have : a ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ ha hab 2
    have h3 : 0 ≤ D * b ^ 2 * Real.exp (D * b ^ 2) := by positivity
    refine le_trans ?_ (le_add_of_nonneg_right h3)
    gcongr
  rw [e, nrm_const_mul, abs_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left (nrm_sum_le _ _ fun ε _ =>
    (memLp_exp_evid h ρ 1 _ ENNReal.ofNat_ne_top).sub
      (memLp_exp_evid h ρ s _ ENNReal.ofNat_ne_top)) (by positivity)).trans ?_
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ε _ => h1 ε) (by positivity)).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, card_signs, one_mul]

theorem integral_ch_sub_le {ρ : ℝ} (hρ : ρ ^ 2 ≤ 1) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) {s : ℝ≥0}
    (hs : s ≤ 1) {H : Ω → ℝ} (hH : Measurable[past (Sum.elim B A) s] H)
    (h01 : ∀ᵐ ω ∂P, 0 ≤ H ω ∧ H ω ≤ 1) :
    ∫ ω, H ω * (ch a (evid B A ρ 1 ω) - ch a (evid B A ρ s ω)) ∂P ≤
      mvK D b * (1 - (s : ℝ)) := by
  have : IsProbabilityMeasure P := h.independent.isProbabilityMeasure
  have hH2 : MemLp H 2 P :=
    memLp_of_unit (hH.mono (h.past_le s) le_rfl).aestronglyMeasurable h01
  have hr0 := one_sub_nonneg hs
  have hr1 := one_sub_le_one s
  set r := 1 - (s : ℝ) with hr
  have hD : (0 : ℝ) ≤ D := Nat.cast_nonneg D
  have e : (fun ω => H ω * (ch a (evid B A ρ 1 ω) - ch a (evid B A ρ s ω))) = fun ω =>
      ∑ ε : Fin D → Bool, (1 / 2 : ℝ) ^ D *
        (H ω * Real.exp (∑ i, a * sg ε i * evid B A ρ 1 ω i) -
        H ω * Real.exp (∑ i, a * sg ε i * evid B A ρ s ω i)) := by
    ext ω; rw [ch_eq, ch_eq, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum]; ring
  have i1 : ∀ (t : ℝ≥0) (v : Fin D → ℝ), Integrable (fun ω => H ω *
      Real.exp (∑ i, v i * evid B A ρ t ω i)) P := fun t v =>
    integrable_mul' hH2 (memLp_exp_evid h ρ t v ENNReal.ofNat_ne_top)
  have h1 : ∀ ε : Fin D → Bool, ∫ ω, (H ω * Real.exp (∑ i, a * sg ε i * evid B A ρ 1 ω i) -
        H ω * Real.exp (∑ i, a * sg ε i * evid B A ρ s ω i)) ∂P ≤ mvK D b * r := by
    intro ε
    rw [integral_sub (i1 1 _) (i1 s _), integral_mul_exp_evid h hρ _ hs hH, sum_sg_sq]
    set x := D * a ^ 2 with hx
    have hx0 : 0 ≤ x := by positivity
    have hxb : x ≤ D * b ^ 2 := by
      have : a ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ ha hab 2
      exact mul_le_mul_of_nonneg_left this hD
    have h2 : ∫ ω, H ω * Real.exp (∑ i, a * sg ε i * evid B A ρ s ω i) ∂P ≤ Real.exp (x / 2) := by
      refine le_trans (integral_mono_ae (i1 s _) ((memLp_exp_evid h ρ s _
        ENNReal.one_ne_top).integrable le_rfl) (h01.mono fun ω hω =>
          mul_le_of_le_one_left (Real.exp_pos _).le hω.2)) ?_
      have := integral_exp_evid_le h hρ (fun i => a * sg ε i) hs
      rwa [sum_sg_sq] at this
    have h2' : 0 ≤ ∫ ω, H ω * Real.exp (∑ i, a * sg ε i * evid B A ρ s ω i) ∂P :=
      integral_nonneg_of_ae (h01.mono fun ω hω => mul_nonneg hω.1 (Real.exp_pos _).le)
    have h3 : Real.exp (x * r / 2) - 1 ≤ x * r / 2 * Real.exp (x / 2) := by
      have h6 := Real.add_one_le_exp (-(x * r / 2))
      have h7 : Real.exp (x * r / 2) * Real.exp (-(x * r / 2)) = 1 := by
        rw [← Real.exp_add]; simp
      have h8 : Real.exp (x * r / 2) ≤ Real.exp (x / 2) :=
        Real.exp_le_exp.2 (by nlinarith)
      have h9 := Real.exp_pos (x * r / 2)
      have h10 : 0 ≤ x * r / 2 := by positivity
      nlinarith
    have h3' : 0 ≤ Real.exp (x * r / 2) - 1 := by
      have := Real.one_le_exp (show 0 ≤ x * r / 2 by positivity); linarith
    have h4 : x * r / 2 * (Real.exp (x / 2) * Real.exp (x / 2)) ≤ mvK D b * r := by
      rw [← Real.exp_add, add_halves]
      have h5 : x * Real.exp x ≤ D * b ^ 2 * Real.exp (D * b ^ 2) := by gcongr
      have h6 : 0 ≤ Real.exp (2 * (D * b ^ 2)) * √(2 * (D * b ^ 2)) := by positivity
      have h7 : x * Real.exp x ≤ mvK D b := by unfold mvK; linarith
      have h8 : 0 ≤ x * Real.exp x := by positivity
      nlinarith
    calc _ = (∫ ω, H ω * Real.exp (∑ i, a * sg ε i * evid B A ρ s ω i) ∂P) *
          (Real.exp (x * r / 2) - 1) := by ring
      _ ≤ Real.exp (x / 2) * (x * r / 2 * Real.exp (x / 2)) :=
          mul_le_mul h2 h3 h3' (Real.exp_pos _).le
      _ = x * r / 2 * (Real.exp (x / 2) * Real.exp (x / 2)) := by ring
      _ ≤ _ := h4
  have i2 : ∀ ε : Fin D → Bool, Integrable (fun ω => (1 / 2 : ℝ) ^ D *
      (H ω * Real.exp (∑ i, a * sg ε i * evid B A ρ 1 ω i) -
        H ω * Real.exp (∑ i, a * sg ε i * evid B A ρ s ω i))) P := fun ε =>
    ((i1 1 _).sub (i1 s _)).const_mul _
  rw [e, integral_finsetSum _ fun ε _ => i2 ε]
  simp_rw [integral_const_mul]
  refine (Finset.sum_le_sum fun ε _ => mul_le_mul_of_nonneg_left (h1 ε) (by positivity)).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, mul_comm (Finset.card _ : ℝ), card_signs, one_mul]

end MartingalePowerUnknownTickSizesSynthesis
