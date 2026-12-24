/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import MartingalePowerUnknownTickSizesSynthesis.BrownianExistence
public import MartingalePowerUnknownTickSizesSynthesis.Defs
public import MartingalePowerUnknownTickSizesSynthesis.Main
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Sanity checks

Section 1 shows that the hypotheses of each compared theorem can be met, including the Brownian
ones. Section 2 gives each definition one test that holds and one that fails.
-/

@[expose] public section

namespace MartingalePowerUnknownTickSizesSynthesis

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators Classical NNReal

/-! ## 1. The hypotheses can be met -/

/-- The uniform law on a nonempty set of magnitudes has full support. -/
theorem fullLaw_uniform (R : Finset ℝ) (hR : R.Nonempty) :
    FullLaw (fun _ : {r // r ∈ R} => (R.card : ℝ)⁻¹) := by
  have h : (0 : ℝ) < R.card := by exact_mod_cast hR.card_pos
  refine ⟨fun _ => inv_pos.2 h, ?_⟩
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, mul_inv_cancel₀ h.ne']

private theorem pos_mem_pair : ∀ r ∈ ({1, 2} : Finset ℝ), 0 < r := by
  intro r hr
  simp only [Finset.mem_insert, Finset.mem_singleton] at hr
  rcases hr with rfl | rfl <;> norm_num

private theorem card_pair : 2 ≤ ({1, 2} : Finset ℝ).card := by
  rw [Finset.card_pair (by norm_num)]

private theorem pos_mem_Icc : ∀ u ∈ Set.Icc (1 : ℝ) 2, 0 < u := fun _ hu =>
  lt_of_lt_of_le one_pos hu.1

private theorem half_mem : (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1 := by norm_num

/-- Lebesgue measure on `[1, 2]` is a strength law. -/
theorem isStrengthLaw_uniform :
    IsStrengthLaw (Set.Icc 1 2) (volume.restrict (Set.Icc (1 : ℝ) 2)) := by
  refine ⟨⟨?_⟩, ?_⟩
  · rw [Measure.restrict_apply_univ, Real.volume_Icc]; norm_num
  · rw [Measure.restrict_apply measurableSet_Icc.compl, Set.compl_inter_self, measure_empty]

theorem ratio_mem_Ioo_witness :
    ∃ (R : Finset ℝ) (_ : ∀ r ∈ R, 0 < r) (_ : 2 ≤ R.card) (ν : {r // r ∈ R} → ℝ)
      (_ : FullLaw ν), True :=
  ⟨{1, 2}, pos_mem_pair, card_pair, _, fullLaw_uniform _ (by simp), trivial⟩

theorem memory_threshold_witness :
    ∃ (R : Finset ℝ) (_ : ∀ r ∈ R, 0 < r) (_ : 2 ≤ R.card) (α : ℝ) (_ : 0 < α ∧ α < 1)
      (ν : {r // r ∈ R} → ℝ) (_ : FullLaw ν) (K : Set ℝ) (_ : IsCompact K) (_ : ∀ u ∈ K, 0 < u)
      (_ : K.Nontrivial), True :=
  ⟨{1, 2}, pos_mem_pair, card_pair, 1 / 2, half_mem, _, fullLaw_uniform _ (by simp),
    Set.Icc 1 2, isCompact_Icc, pos_mem_Icc, ⟨1, by norm_num, 2, by norm_num, by norm_num⟩, trivial⟩

theorem growing_memory_power_witness :
    ∃ (R : Finset ℝ) (_ : ∀ r ∈ R, 0 < r) (_ : 2 ≤ R.card) (α : ℝ) (_ : 0 < α ∧ α < 1), True :=
  ⟨{1, 2}, pos_mem_pair, card_pair, 1 / 2, half_mem, trivial⟩

theorem brownian_optimizer_and_duality_witness.{u} :
    ∃ (ρ : ℝ) (_ : 0 < ρ ∧ ρ < 1) (α : ℝ) (_ : 0 < α ∧ α < 1) (m : ℕ) (_ : 1 ≤ m) (K : Set ℝ)
      (_ : IsCompact K) (_ : ∀ u ∈ K, 0 < u) (π : Measure ℝ) (_ : IsStrengthLaw K π) (Ω : Type u)
      (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (B : Fin (2 ^ m) → ℝ≥0 → Ω → ℝ) (A : Fin (2 ^ m) → ℝ≥0 → Ω → ℝ)
      (_ : IsBrownianFamily (Sum.elim B A) P), True := by
  obtain ⟨Ω, i1, P, i2, B, A, h⟩ := exists_brownianPair.{u} (2 ^ 1)
  exact ⟨1 / 2, half_mem, 1 / 2, half_mem, 1, le_rfl, Set.Icc 1 2, isCompact_Icc, pos_mem_Icc, _,
    isStrengthLaw_uniform, Ω, i1, P, i2, B, A, h, trivial⟩

theorem fixed_memory_average_power_witness.{u} :
    ∃ (R : Finset ℝ) (_ : ∀ r ∈ R, 0 < r) (_ : 2 ≤ R.card) (α : ℝ) (_ : 0 < α ∧ α < 1)
      (ν : {r // r ∈ R} → ℝ) (_ : FullLaw ν) (K : Set ℝ) (_ : IsCompact K) (_ : ∀ u ∈ K, 0 < u)
      (m : ℕ) (_ : 1 ≤ m) (s : ℕ → ℝ → ℝ) (_ : ∀ n, Measurable (s n))
      (_ : TendstoUniformlyOn s id atTop K) (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (_ : IsProbabilityMeasure P) (B : Fin (2 ^ m) → ℝ≥0 → Ω → ℝ)
      (A : Fin (2 ^ m) → ℝ≥0 → Ω → ℝ) (_ : IsBrownianFamily (Sum.elim B A) P) (ε : ℝ)
      (_ : ε > 0), True := by
  obtain ⟨Ω, i1, P, i2, B, A, h⟩ := exists_brownianPair.{u} (2 ^ 1)
  exact ⟨{1, 2}, pos_mem_pair, card_pair, 1 / 2, half_mem, _, fullLaw_uniform _ (by simp),
    Set.Icc 1 2, isCompact_Icc, pos_mem_Icc, 1, le_rfl, fun _ => id, fun _ => measurable_id,
    fun v hv => Eventually.of_forall fun _ _ _ => refl_mem_uniformity hv, Ω, i1, P, i2, B, A, h, 1,
    one_pos, trivial⟩

theorem fixed_memory_loss_witness.{u} :
    ∃ (R : Finset ℝ) (_ : ∀ r ∈ R, 0 < r) (_ : 2 ≤ R.card) (α : ℝ) (_ : 0 < α ∧ α < 1)
      (ν : {r // r ∈ R} → ℝ) (_ : FullLaw ν) (K : Set ℝ) (_ : IsCompact K) (_ : ∀ u ∈ K, 0 < u)
      (_ : K.Nonempty) (m : ℕ) (_ : 1 ≤ m) (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (_ : IsProbabilityMeasure P) (B : Fin (2 ^ m) → ℝ≥0 → Ω → ℝ)
      (A : Fin (2 ^ m) → ℝ≥0 → Ω → ℝ) (_ : IsBrownianFamily (Sum.elim B A) P), True := by
  obtain ⟨Ω, i1, P, i2, B, A, h⟩ := exists_brownianPair.{u} (2 ^ 1)
  exact ⟨{1, 2}, pos_mem_pair, card_pair, 1 / 2, half_mem, _, fullLaw_uniform _ (by simp),
    Set.Icc 1 2, isCompact_Icc, pos_mem_Icc, ⟨1, by norm_num⟩, 1, le_rfl, Ω, i1, P, i2, B, A, h,
    trivial⟩

theorem mixture_gap_pos_witness.{u} :
    ∃ (ρ : ℝ) (_ : 0 < ρ ∧ ρ < 1) (α : ℝ) (_ : 0 < α ∧ α < 1) (m : ℕ) (_ : 1 ≤ m) (K : Set ℝ)
      (_ : IsCompact K) (_ : ∀ u ∈ K, 0 < u) (π : Measure ℝ) (_ : IsStrengthLaw K π)
      (_ : ∀ u, π ≠ Measure.dirac u) (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (_ : IsProbabilityMeasure P) (B : Fin (2 ^ m) → ℝ≥0 → Ω → ℝ)
      (A : Fin (2 ^ m) → ℝ≥0 → Ω → ℝ) (_ : IsBrownianFamily (Sum.elim B A) P), True := by
  obtain ⟨Ω, i1, P, i2, B, A, h⟩ := exists_brownianPair.{u} (2 ^ 1)
  refine ⟨1 / 2, half_mem, 1 / 2, half_mem, 1, le_rfl, Set.Icc 1 2, isCompact_Icc, pos_mem_Icc, _,
    isStrengthLaw_uniform, fun u hu => ?_, Ω, i1, P, i2, B, A, h, trivial⟩
  have h1 := congrArg (fun μ : Measure ℝ => μ {u}) hu
  simp at h1

theorem fixed_memory_attainment_witness :
    ∃ (R : Finset ℝ) (_ : ∀ r ∈ R, 0 < r) (_ : 2 ≤ R.card) (α : ℝ) (_ : 0 < α ∧ α < 1)
      (K : Set ℝ) (_ : IsCompact K) (_ : ∀ u ∈ K, 0 < u) (_ : K.Nonempty) (m : ℕ)
      (_ : 1 ≤ m), True :=
  ⟨{1, 2}, pos_mem_pair, card_pair, 1 / 2, half_mem, Set.Icc 1 2, isCompact_Icc, pos_mem_Icc,
    ⟨1, by norm_num⟩, 1, le_rfl, trivial⟩

/-- At every memory `m` there are independent `2 ^ m`-dimensional Brownian motions `B` and `A`. -/
theorem brownian_hypothesis_witness.{u} (m : ℕ) :
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (B : Fin (2 ^ m) → ℝ≥0 → Ω → ℝ) (A : Fin (2 ^ m) → ℝ≥0 → Ω → ℝ),
      IsBrownianFamily (Sum.elim B A) P :=
  exists_brownianPair (2 ^ m)

/-- Sequences as in the first part of `memory_threshold` and in `growing_memory_power` exist, with
noise means in `(0, 1)` whose strength `θ² √h` has a positive limit. -/
theorem sequence_hypotheses_witness :
    ∃ (m n : ℕ → ℕ) (θ : ℕ → ℝ) (τ : ℝ), (∀ i, 1 ≤ m i) ∧ Tendsto m atTop atTop ∧
      Tendsto n atTop atTop ∧ Tendsto (fun i => pairs (m i) (n i)) atTop atTop ∧
      (∀ i, 0 < θ i ∧ θ i < 1) ∧ 0 < τ ∧
      Tendsto (fun i => θ i ^ 2 * √(pairs (m i) (n i))) atTop (𝓝 τ) := by
  have hp : ∀ i : ℕ, (2 : ℝ) ^ i ≤ pairs (i + 1) (4 ^ (i + 1)) := by
    intro i
    have h1 : (1 : ℝ) ≤ 2 ^ i := one_le_pow₀ (by norm_num)
    have h4 : (4 : ℝ) ^ (i + 1) = 4 * (2 ^ i * 2 ^ i) := by
      rw [pow_succ, show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]; ring
    unfold pairs
    push_cast
    rw [le_div_iff₀ (by positivity), h4, pow_succ]
    nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h1), mul_pos (one_pos.trans_le h1)
      (one_pos.trans_le h1), mul_le_mul h1 h1 zero_le_one (zero_le_one.trans h1),
      mul_pos (mul_pos (one_pos.trans_le h1) (one_pos.trans_le h1))
        (mul_pos (one_pos.trans_le h1) (one_pos.trans_le h1)),
      mul_le_mul (mul_le_mul h1 h1 zero_le_one (zero_le_one.trans h1))
        (mul_le_mul h1 h1 zero_le_one (zero_le_one.trans h1)) (by norm_num) (by positivity)]
  have hp1 : ∀ i : ℕ, 1 ≤ √(pairs (i + 1) (4 ^ (i + 1))) := fun i =>
    Real.one_le_sqrt.2 ((one_le_pow₀ (by norm_num)).trans (hp i))
  refine ⟨fun i => i + 1, fun i => 4 ^ (i + 1),
    fun i => √(1 / 2 / √(pairs (i + 1) (4 ^ (i + 1)))), 1 / 2, fun i => Nat.le_add_left 1 i,
    tendsto_add_atTop_nat 1,
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num)).comp (tendsto_add_atTop_nat 1),
    tendsto_atTop_mono hp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num)), fun i => ⟨?_, ?_⟩,
    by norm_num, ?_⟩
  · have := hp1 i
    positivity
  · rw [Real.sqrt_lt' one_pos, one_pow, div_lt_one (one_pos.trans_le (hp1 i))]
    linarith [hp1 i]
  · refine tendsto_const_nhds.congr fun i => ?_
    have := hp1 i
    rw [Real.sq_sqrt (by positivity), div_mul_cancel₀ _ (by positivity)]

/-! ## 2. Tests of the definitions -/

section Finite

variable {R : Finset ℝ}

private theorem sum_table {M : Type*} [AddCommMonoid M] (g : ((Fin 0 → Bool) → Bool) → M) :
    ∑ H, g H = g (fun _ => true) + g (fun _ => false) := by
  rw [← (Equiv.funUnique (Fin 0 → Bool) Bool).symm.sum_comp, Fintype.sum_bool]
  rfl

private theorem sum_one_tick (f : Rec R 0 1 → ℝ) :
    ∑ ω, f ω = ∑ r, (f (default, fun _ => (r, true)) + f (default, fun _ => (r, false))) := by
  rw [Fintype.sum_prod_type, Fintype.sum_unique,
    ← (Equiv.funUnique (Fin 1) ({r // r ∈ R} × Bool)).symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Fintype.sum_bool]
  exact congrArg₂ (· + ·) (congrArg f (Prod.ext (Subsingleton.elim _ _) (funext fun _ => rfl)))
    (congrArg f (Prod.ext (Subsingleton.elim _ _) (funext fun _ => rfl)))

private theorem sum_no_tick (f : Rec R 0 0 → ℝ) : ∑ ω, f ω = f default := by
  rw [Fintype.sum_prod_type, Fintype.sum_unique, Fintype.sum_unique]
  exact congrArg f (Subsingleton.elim _ _)

theorem rec_card_test : Fintype.card (Rec {1} 1 1) = 4 := by
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_prod, Fintype.card_coe]
  simp

theorem rec_neg : ¬ Subsingleton (Rec R 1 0) := by
  intro h
  have h1 := h.elim ((fun _ => true, Fin.elim0) : Rec R 1 0) (fun _ => false, Fin.elim0)
  exact Bool.noConfusion (congrFun (congrArg Prod.fst h1) 0)

theorem sgn_test : sgn true = 1 ∧ sgn false = -1 := ⟨rfl, rfl⟩

theorem sgn_neg : sgn false ≠ 1 := by simp only [sgn]; norm_num

/-- With two initial signs and three ticks, position `1` is the second initial sign and position `3`
is the sign of the second tick. -/
theorem sig_test (ω : Rec R 2 3) : sig ω 1 = ω.1 1 ∧ sig ω 3 = (ω.2 1).2 := ⟨rfl, rfl⟩

theorem sig_neg (ω : Rec R 1 1) (h0 : ω.1 0 = true) (h1 : (ω.2 0).2 = false) :
    sig ω 1 ≠ sig ω 0 := by
  rw [show sig ω 1 = (ω.2 0).2 from rfl, show sig ω 0 = ω.1 0 from rfl, h0, h1]
  exact Bool.false_ne_true

/-- With memory two, the word before the second tick is the last initial sign, then the sign of the
first tick. -/
theorem word_test (ω : Rec R 2 2) : word ω 1 = ![ω.1 1, (ω.2 0).2] := by
  funext j
  fin_cases j <;> rfl

/-- The word before a tick does not contain the sign of that tick. -/
theorem word_neg (ω : Rec R 1 1) (h0 : ω.1 0 = true) (h1 : (ω.2 0).2 = false) :
    word ω 0 ≠ fun _ => (ω.2 0).2 := by
  intro h
  have h2 : ω.1 0 = (ω.2 0).2 := congrFun h 0
  rw [h0, h1] at h2
  exact Bool.false_ne_true h2.symm

theorem tick_test (ω : Rec R 0 1) (h : (ω.2 0).2 = false) : tick ω 0 = -((ω.2 0).1 : ℝ) := by
  simp [tick, h, sgn]

theorem tick_neg (hR : ∀ r ∈ R, 0 < r) (ω : Rec R 0 1) (h : (ω.2 0).2 = false) :
    tick ω 0 ≠ ((ω.2 0).1 : ℝ) := by
  have := hR _ (ω.2 0).1.2
  rw [tick_test ω h]
  linarith

theorem samePast_test (ω ω' : Rec R 1 1) : SamePast 0 ω ω' ↔ ω.1 = ω'.1 :=
  ⟨fun h => h.1, fun h => ⟨h, fun _ hs => absurd hs (Nat.not_lt_zero _)⟩⟩

theorem samePast_neg (ω ω' : Rec R 0 1) (h : ω.2 0 ≠ ω'.2 0) : ¬ SamePast 1 ω ω' :=
  fun hs => h (hs.2 0 (by simp))

private theorem samePast_zero (ω ω' : Rec R 0 1) (t : Fin 1) : SamePast t.val ω ω' :=
  ⟨Subsingleton.elim _ _, fun s hs => absurd hs (by omega)⟩

/-- One tick with a fair sign and an independent magnitude is a null law. -/
theorem isNull_test (ν : {r // r ∈ R} → ℝ) (hν : FullLaw ν) :
    IsNull (fun ω : Rec R 0 1 => ν (ω.2 0).1 / 2) := by
  refine ⟨fun ω => by have := hν.1 (ω.2 0).1; positivity, ?_, fun t ω => ?_⟩
  · rw [sum_one_tick, ← hν.2]
    exact Finset.sum_congr rfl fun r _ => by ring
  · simp_rw [ite_eq_left (samePast_zero ω _ t)]
    rw [sum_one_tick]
    refine Finset.sum_eq_zero fun r _ => ?_
    simp [tick, sgn]

/-- One tick that is always up is not a null law. -/
theorem isNull_neg (hR : ∀ r ∈ R, 0 < r) (ν : {r // r ∈ R} → ℝ) (hν : FullLaw ν) :
    ¬ IsNull (fun ω : Rec R 0 1 => if (ω.2 0).2 then ν (ω.2 0).1 else 0) := by
  rintro ⟨-, -, h⟩
  have hne : (Finset.univ : Finset {r // r ∈ R}).Nonempty := by
    by_contra h0
    rw [Finset.not_nonempty_iff_eq_empty] at h0
    have := hν.2
    rw [h0, Finset.sum_empty] at this
    exact zero_ne_one this
  obtain ⟨r₀, -⟩ := hne
  have h1 := h 0 (default, fun _ => (r₀, true))
  simp_rw [ite_eq_left (samePast_zero _ _ (0 : Fin 1))] at h1
  rw [sum_one_tick] at h1
  have h2 : 0 < ∑ r : {r // r ∈ R}, ν r * (r : ℝ) :=
    Finset.sum_pos (fun r _ => mul_pos (hν.1 r) (hR _ r.2)) ⟨r₀, Finset.mem_univ _⟩
  refine h2.ne' (Eq.trans (Finset.sum_congr rfl fun r _ => ?_) h1)
  simp [tick, sgn]

private theorem alt_two (θ : ℝ) (ν : {r // r ∈ R} → ℝ) (ω : Rec R 0 2)
    (h0 : (ω.2 0).2 = true) (h1 : (ω.2 1).2 = true) :
    alt θ ν ω = ν (ω.2 0).1 * ν (ω.2 1).1 * ((1 + θ ^ 2) / 4) := by
  unfold alt
  rw [sum_table]
  simp only [Fin.prod_univ_two, h0, h1, sgn]
  norm_num
  ring

/-- With no memory there is one hidden sign, so two up ticks have probability `(1 + θ²) / 4` times
the probability of their magnitudes. -/
theorem alt_test (θ : ℝ) (ν : {r // r ∈ R} → ℝ) (ω : Rec R 0 2)
    (h0 : (ω.2 0).2 = true) (h1 : (ω.2 1).2 = true) :
    alt θ ν ω = ν (ω.2 0).1 * ν (ω.2 1).1 * ((1 + θ ^ 2) / 4) := alt_two θ ν ω h0 h1

/-- The alternative differs from fair signs. -/
theorem alt_neg (ν : {r // r ∈ R} → ℝ) (hν : FullLaw ν) (ω : Rec R 0 2)
    (h0 : (ω.2 0).2 = true) (h1 : (ω.2 1).2 = true) :
    alt (1 / 2) ν ω ≠ ν (ω.2 0).1 * ν (ω.2 1).1 * (1 / 4) := by
  have := mul_pos (hν.1 (ω.2 0).1) (hν.1 (ω.2 1).1)
  rw [alt_two _ ν ω h0 h1]
  intro h
  have := mul_left_cancel₀ this.ne' h
  norm_num at this

theorem capital_test (α : ℝ) (y : Fin 1 → Rec R 0 1 → ℝ) (ω : Rec R 0 1) :
    capital α y 0 ω = α ∧ capital α y 1 ω = α + y 0 ω * tick ω 0 := by
  constructor <;> simp [capital]

theorem capital_neg (hR : ∀ r ∈ R, 0 < r) (α : ℝ) (ω : Rec R 0 1) (h : (ω.2 0).2 = false) :
    capital α (fun _ _ => 1) 1 ω ≠ α := by
  have := hR _ (ω.2 0).1.2
  rw [(capital_test α _ ω).2, tick_test ω h]
  linarith

theorem adm_test {m n : ℕ} (α : ℝ) (hα : 0 ≤ α) :
    Adm α (fun (_ : Fin n) (_ : Rec R m n) => (0 : ℝ)) :=
  ⟨fun _ _ _ _ => rfl, fun k _ ω => by simpa [capital] using hα⟩

/-- A stake that can lead to debt is not admissible. -/
theorem adm_neg_debt (hR : ∀ r ∈ R, 0 < r) (hne : R.Nonempty) :
    ¬ Adm 0 (fun (_ : Fin 1) (_ : Rec R 0 1) => (1 : ℝ)) := by
  rintro ⟨-, h⟩
  obtain ⟨r, hr⟩ := hne
  have h1 := h 1 le_rfl (default, fun _ => (⟨r, hr⟩, false))
  rw [(capital_test 0 _ _).2, tick_test _ rfl] at h1
  have := hR r hr
  simp only at h1
  linarith

/-- A stake that uses the sign of the current tick is not admissible. -/
theorem adm_neg_foresight (hne : R.Nonempty) (α : ℝ) :
    ¬ Adm α (fun (t : Fin 1) (ω : Rec R 0 1) => if (ω.2 t).2 then (1 : ℝ) else 0) := by
  rintro ⟨h, -⟩
  obtain ⟨r, hr⟩ := hne
  have h1 := h 0 (default, fun _ => (⟨r, hr⟩, true)) (default, fun _ => (⟨r, hr⟩, false))
    (samePast_zero _ _ 0)
  simp at h1

theorem tradePayoff_test {m n : ℕ} (ω : Rec R m n) : tradePayoff 1 (fun _ _ => 0) ω = 1 := by
  simp [tradePayoff, capital]

theorem tradePayoff_neg {m n : ℕ} (ω : Rec R m n) :
    tradePayoff (1 / 2) (fun _ _ => 0) ω ≠ 1 := by
  simp only [tradePayoff, capital, zero_mul, ite_self, Finset.sum_const_zero, add_zero]
  norm_num

theorem tradePayoffs_test {m n : ℕ} : (fun _ => 0) ∈ tradePayoffs R m n (1 / 2) := by
  refine ⟨fun _ _ => 0, adm_test _ (by norm_num), funext fun ω => ?_⟩
  simp only [tradePayoff, capital, zero_mul, ite_self, Finset.sum_const_zero, add_zero]
  norm_num

private theorem tradePayoffs_none : tradePayoffs R 0 0 (1 / 2) = {fun _ => 0} := by
  refine Set.eq_singleton_iff_unique_mem.2 ⟨tradePayoffs_test, ?_⟩
  rintro f ⟨y, -, rfl⟩
  funext ω
  simp only [tradePayoff, capital, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
  norm_num

theorem tradePayoffs_neg : (fun _ => 1) ∉ tradePayoffs R 0 0 (1 / 2) := by
  rw [tradePayoffs_none, Set.mem_singleton_iff]
  intro h
  exact one_ne_zero (congrFun h default)

private theorem isNull_none : IsNull (fun _ : Rec R 0 0 => 1) :=
  ⟨fun _ => zero_le_one, sum_no_tick _, fun t => t.elim0⟩

private theorem mem_randPayoffs_none {α : ℝ} {f : Rec R 0 0 → ℝ} (h : f ∈ randPayoffs R 0 0 α) :
    f default ≤ α := by
  have := h.2 _ isNull_none
  rwa [sum_no_tick, one_mul] at this

theorem randPayoffs_test {m n : ℕ} (α : ℝ) (hα : 0 ≤ α ∧ α ≤ 1) :
    (fun _ => α) ∈ randPayoffs R m n α :=
  ⟨fun _ => hα, fun Q hQ => by rw [← Finset.sum_mul, hQ.2.1, one_mul]⟩

theorem randPayoffs_neg : (fun _ => 1) ∉ randPayoffs R 0 0 (1 / 2) := by
  intro h
  have := mem_randPayoffs_none h
  norm_num at this

theorem pairs_test : pairs 1 5 = 5 := by norm_num [pairs]

theorem pairs_neg : pairs 1 5 ≠ 10 := by norm_num [pairs]

/-- The signal at strength `u` satisfies `θ² √h = u`. -/
theorem signal_test {m n : ℕ} {u : ℝ} (h : 0 < pairs m n) (hu : 0 ≤ u) :
    signal m n u ^ 2 * √(pairs m n) = u := by
  have := Real.sqrt_pos.2 h
  rw [signal, Real.sq_sqrt (by positivity), div_mul_cancel₀ _ this.ne']

theorem signal_neg : signal 1 5 0 ≠ 1 := by simp [signal]

private theorem alt_none (θ : ℝ) (ν : {r // r ∈ R} → ℝ) (ω : Rec R 0 0) : alt θ ν ω = 1 := by
  unfold alt
  rw [sum_table]
  simp
  norm_num

theorem power_test (θ : ℝ) (ν : {r // r ∈ R} → ℝ) (c : ℝ) :
    power θ ν (fun _ : Rec R 0 0 => c) = c := by
  rw [power, sum_no_tick, alt_none, one_mul]

theorem power_neg (θ : ℝ) (ν : {r // r ∈ R} → ℝ) : power θ ν (fun _ : Rec R 0 0 => 0) ≠ 1 := by
  rw [power_test]; exact zero_ne_one

private theorem isGreatest_power (θ α : ℝ) (hα : 0 ≤ α ∧ α ≤ 1) (ν : {r // r ∈ R} → ℝ) :
    IsGreatest (power θ ν '' randPayoffs R 0 0 α) α := by
  refine ⟨⟨_, randPayoffs_test α hα, power_test θ ν α⟩, ?_⟩
  rintro _ ⟨f, hf, rfl⟩
  rw [power, sum_no_tick, alt_none, one_mul]
  exact mem_randPayoffs_none hf

theorem optPower_test (θ α : ℝ) (hα : 0 ≤ α ∧ α ≤ 1) (ν : {r // r ∈ R} → ℝ) :
    optPower (randPayoffs R 0 0 α) θ ν = α := (isGreatest_power θ α hα ν).csSup_eq

theorem optPower_neg (θ : ℝ) (ν : {r // r ∈ R} → ℝ) :
    optPower (randPayoffs R 0 0 (1 / 2)) θ ν ≠ 1 := by
  rw [optPower_test θ (1 / 2) (by norm_num)]; norm_num

/-- With no ticks, the payoff `0` loses the whole benchmark power `α`. -/
theorem worstLoss_test (α : ℝ) (hα : 0 ≤ α ∧ α ≤ 1) (ν : {r // r ∈ R} → ℝ) :
    worstLoss α ν {1} (fun _ : Rec R 0 0 => 0) = α := by
  unfold worstLoss
  simp_rw [optPower_test _ α hα, power_test, sub_zero]
  exact ciSup_const

theorem worstLoss_neg (ν : {r // r ∈ R} → ℝ) :
    worstLoss (1 / 2) ν {1} (fun _ : Rec R 0 0 => 0) ≠ 0 := by
  rw [worstLoss_test (1 / 2) (by norm_num)]; norm_num

theorem minLoss_test (ν : {r // r ∈ R} → ℝ) :
    minLoss (tradePayoffs R 0 0 (1 / 2)) (1 / 2) ν {1} = 1 / 2 := by
  rw [minLoss, tradePayoffs_none, Set.image_singleton, worstLoss_test (1 / 2) (by norm_num),
    csInf_singleton]

theorem minLoss_neg (ν : {r // r ∈ R} → ℝ) :
    minLoss (tradePayoffs R 0 0 (1 / 2)) (1 / 2) ν {1} ≠ 0 := by
  rw [minLoss_test]; norm_num

theorem avgPower_test {m n : ℕ} (ν : {r // r ∈ R} → ℝ) (u : ℝ) (f : Rec R m n → ℝ) :
    avgPower ν (Measure.dirac u) f = power (signal m n u) ν f := integral_dirac _ _

theorem avgPower_neg (ν : {r // r ∈ R} → ℝ) :
    avgPower ν (Measure.dirac 1) (fun _ : Rec R 0 0 => 0) ≠ 1 := by
  rw [avgPower_test]; exact power_neg _ ν

theorem optAvgPower_test (α : ℝ) (hα : 0 ≤ α ∧ α ≤ 1) (ν : {r // r ∈ R} → ℝ) :
    optAvgPower (randPayoffs R 0 0 α) ν (Measure.dirac 1) = α := by
  unfold optAvgPower
  rw [Set.image_congr fun f _ => avgPower_test ν 1 f]
  exact (isGreatest_power _ α hα ν).csSup_eq

theorem optAvgPower_neg (ν : {r // r ∈ R} → ℝ) :
    optAvgPower (randPayoffs R 0 0 (1 / 2)) ν (Measure.dirac 1) ≠ 1 := by
  rw [optAvgPower_test (1 / 2) (by norm_num)]; norm_num

theorem fullLaw_test : FullLaw (fun _ : {r // r ∈ ({1, 2} : Finset ℝ)} => (1 / 2 : ℝ)) := by
  have h := fullLaw_uniform ({1, 2} : Finset ℝ) (by simp)
  rw [Finset.card_pair (by norm_num)] at h
  simpa using h

theorem fullLaw_neg : ¬ FullLaw (fun _ : {r // r ∈ R} => (0 : ℝ)) := by
  rintro ⟨-, h⟩
  rw [Finset.sum_const_zero] at h
  exact zero_ne_one h

theorem ratio_test :
    ratio (fun _ : {r // r ∈ ({1, 2} : Finset ℝ)} => (1 / 2 : ℝ)) = 3 / 2 / √(5 / 2) := by
  unfold ratio
  rw [Finset.sum_coe_sort ({1, 2} : Finset ℝ) fun r => 1 / 2 * r,
    Finset.sum_coe_sort ({1, 2} : Finset ℝ) fun r => 1 / 2 * r ^ 2,
    Finset.sum_pair (by norm_num), Finset.sum_pair (by norm_num)]
  norm_num

theorem ratio_neg : ratio (fun _ : {r // r ∈ ({1, 2} : Finset ℝ)} => (1 / 2 : ℝ)) ≠ 1 := by
  rw [ratio_test]
  have h : (3 / 2 : ℝ) < √(5 / 2) := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  exact ((div_lt_one (by linarith)).2 h).ne

end Finite

section Normal

theorem Phi_test : Phi 0 = 1 / 2 := by
  have h0 : NullSingletonClass (gaussianReal 0 1) :=
    nullSingletonClass_gaussianReal one_ne_zero
  have h1 : (gaussianReal 0 1).real (Set.Iic 0) = (gaussianReal 0 1).real (Set.Ici 0) := by
    have h := gaussianReal_map_neg (μ := 0) (v := 1)
    rw [neg_zero] at h
    conv_lhs => rw [← h]
    rw [map_measureReal_apply measurable_neg measurableSet_Iic]
    congr 1
    ext x
    simp
  have h2 : (gaussianReal 0 1).real (Set.Iic 0) + (gaussianReal 0 1).real (Set.Ioi 0) = 1 := by
    rw [← Set.compl_Iic, probReal_add_probReal_compl measurableSet_Iic]
  have h3 : (gaussianReal 0 1).real (Set.Ici 0) = (gaussianReal 0 1).real (Set.Ioi 0) :=
    measureReal_congr Ioi_ae_eq_Ici.symm
  rw [Phi, cdf_eq_real]
  linarith

theorem Phi_ne : Phi 0 ≠ 0 := by rw [Phi_test]; norm_num

theorem PhiInv_test : PhiInv (1 / 2) = 0 := by
  have h : {x | (1 / 2 : ℝ) ≤ Phi x} = Set.Ici 0 := by
    ext x
    refine ⟨fun hx => ?_, fun hx => ?_⟩
    · by_contra hneg
      have hx0 : x < 0 := not_le.1 hneg
      have h1 : (gaussianReal 0 1).real (Set.Ioc x 0) = Phi 0 - Phi x := by
        rw [← Set.Iic_sdiff_Iic, measureReal_sdiff (Set.Iic_subset_Iic.2 hx0.le) measurableSet_Iic,
          Phi, Phi, cdf_eq_real, cdf_eq_real]
      have h2 : (gaussianReal 0 1) (Set.Ioc x 0) ≠ 0 := by
        intro h0
        have := gaussianReal_absolutelyContinuous' 0 one_ne_zero h0
        rw [Real.volume_Ioc, ENNReal.ofReal_eq_zero] at this
        linarith
      have h3 : 0 < (gaussianReal 0 1).real (Set.Ioc x 0) :=
        ENNReal.toReal_pos h2 (measure_ne_top _ _)
      have hx' : (1 / 2 : ℝ) ≤ Phi x := hx
      rw [h1, Phi_test] at h3
      linarith
    · change (1 / 2 : ℝ) ≤ Phi x
      rw [← Phi_test]
      exact monotone_cdf _ hx
  rw [PhiInv, h, csInf_Ici]

theorem PhiInv_neg : PhiInv (1 / 2) ≠ 1 := by rw [PhiInv_test]; exact zero_ne_one

theorem isStrengthLaw_test : IsStrengthLaw {1} (Measure.dirac 1) :=
  ⟨inferInstance, by simp⟩

theorem isStrengthLaw_neg : ¬ IsStrengthLaw {1} (Measure.dirac 2) := by
  rintro ⟨-, h⟩
  simp at h

end Normal

section Brownian

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem isBrownianFamily_test :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (W : Fin 4 → ℝ≥0 → Ω → ℝ), IsBrownianFamily W P := exists_brownianFamily (Fin 4)

omit [IsProbabilityMeasure P] in
/-- The zero process is not a Brownian motion. -/
theorem isBrownianFamily_neg :
    ¬ IsBrownianFamily (fun (_ : Unit) (_ : ℝ≥0) (_ : Ω) => (0 : ℝ)) P := by
  intro h
  have h1 := ((h.brownian ()).hasLaw_eval 1).variance_eq
  rw [variance_id_gaussianReal] at h1
  have h2 : Var[fun _ : Ω => (0 : ℝ); P] = 0 := variance_zero P
  rw [h2] at h1
  norm_num at h1

omit [IsProbabilityMeasure P] in
/-- Two copies of one Brownian motion are not a Brownian family, since they are dependent. -/
theorem isBrownianFamily_neg_copies (w : ℝ≥0 → Ω → ℝ) :
    ¬ IsBrownianFamily (fun _ : Bool => w) P := by
  intro h
  have hi : IndepFun (w 1) (w 1) P :=
    (h.independent.indepFun Bool.false_ne_true).comp (measurable_pi_apply (1 : ℝ≥0))
      (measurable_pi_apply (1 : ℝ≥0))
  have hl := (h.brownian true).hasLaw_eval 1
  have h1 := hi.covariance_eq_zero hl.hasGaussianLaw.memLp_two hl.hasGaussianLaw.memLp_two
  rw [covariance_self hl.aemeasurable, hl.variance_eq, variance_id_gaussianReal] at h1
  norm_num at h1

omit [MeasurableSpace Ω] in
theorem isPastMeasurable_test {ι : Type*} (W : ι → ℝ≥0 → Ω → ℝ) (i : ι) {r s : ℝ≥0}
    (h : r ≤ s) : IsPastMeasurable W s (W i r) := by
  refine Measurable.mono (comap_measurable (W i r)) ?_ le_rfl
  exact le_iSup_of_le i (le_iSup_of_le ⟨r, h⟩ le_rfl)

/-- The value at time one is not determined by the path up to time zero. -/
theorem isPastMeasurable_neg :
    ¬ IsPastMeasurable (fun (_ : Unit) (t : ℝ≥0) (b : Bool) => (t : ℝ) * sgn b) 0
      (fun b => sgn b) := by
  intro h
  have hb : (⨆ _ : Unit, ⨆ r : Set.Iic (0 : ℝ≥0), MeasurableSpace.comap
      (fun b : Bool => ((r : ℝ≥0) : ℝ) * sgn b) inferInstance) = ⊥ := by
    refine le_bot_iff.1 (iSup_le fun _ => iSup_le fun r => ?_)
    have hr : (r : ℝ≥0) = 0 := le_antisymm r.2 zero_le
    simp [hr]
  unfold IsPastMeasurable at h
  rw [hb] at h
  have h1 := h (measurableSet_singleton (1 : ℝ))
  rw [MeasurableSpace.measurableSet_bot_iff] at h1
  rcases h1 with h1 | h1
  · have : true ∈ (∅ : Set Bool) := h1 ▸ (show sgn true = 1 from rfl)
    exact this
  · have : false ∈ (fun b => sgn b) ⁻¹' {(1 : ℝ)} := h1 ▸ Set.mem_univ _
    exact sgn_neg this

omit [MeasurableSpace Ω] in
theorem elementaryIntegrals_test {ι : Type*} {D : ℕ} (W : ι → ℝ≥0 → Ω → ℝ)
    (M : Fin D → ℝ≥0 → Ω → ℝ) (i : Fin D) :
    (fun ω => M i 1 ω - M i 0 ω) ∈ elementaryIntegrals W M :=
  Submodule.subset_span ⟨i, 0, 1, fun _ => 1, zero_le_one, le_rfl, @measurable_const _ _ _ _ _,
    ⟨1, fun _ => by simp⟩, funext fun ω => (one_mul _).symm⟩

omit [MeasurableSpace Ω] in
private theorem elementaryIntegrals_zero {ι : Type*} {D : ℕ} (W : ι → ℝ≥0 → Ω → ℝ) :
    elementaryIntegrals W (fun (_ : Fin D) _ _ => 0) = ⊥ := by
  refine Submodule.span_eq_bot.2 ?_
  rintro _ ⟨i, s, t, G, -, -, -, -, rfl⟩
  funext ω
  simp

/-- Against a path that never moves, only the zero integral is elementary. -/
theorem elementaryIntegrals_neg {ι : Type*} (W : ι → ℝ≥0 → Bool → ℝ) :
    (fun _ => 1) ∉ elementaryIntegrals W (fun (_ : Fin 1) _ _ => 0) := by
  rw [elementaryIntegrals_zero, Submodule.mem_bot]
  intro h
  exact one_ne_zero (congrFun h true)

omit [IsProbabilityMeasure P] in
theorem isItoIntegral_test {D : ℕ} {B A : Fin D → ℝ≥0 → Ω → ℝ}
    (h : IsBrownianFamily (Sum.elim B A) P) (i : Fin D) :
    IsItoIntegral P (Sum.elim B A) B (fun ω => B i 1 ω - B i 0 ω) := by
  have hB := h.brownian (Sum.inl i)
  refine ⟨(hB.hasLaw_eval 1).hasGaussianLaw.memLp_two.sub
    (hB.hasLaw_eval 0).hasGaussianLaw.memLp_two, fun ε hε => ⟨_, elementaryIntegrals_test _ B i, ?_⟩⟩
  simpa using hε

theorem isItoIntegral_neg {ι : Type*} (W : ι → ℝ≥0 → Ω → ℝ) :
    ¬ IsItoIntegral P W (fun (_ : Fin 1) _ _ => 0) (fun _ => 1) := by
  rintro ⟨-, h⟩
  obtain ⟨I, hI, h1⟩ := h 1 one_pos
  rw [elementaryIntegrals_zero, Submodule.mem_bot] at hI
  subst hI
  simp at h1

omit [IsProbabilityMeasure P] in
theorem isBrownianPayoff_test {D : ℕ} (B A : Fin D → ℝ≥0 → Ω → ℝ) {c : ℝ} (hc : 0 ≤ c ∧ c ≤ 1) :
    IsBrownianPayoff P B A c (fun _ => c) := by
  refine ⟨Eventually.of_forall fun _ => hc, ?_, fun ε hε => ⟨0, Submodule.zero_mem _, ?_⟩⟩
  · simp
  · simpa using hε

omit [IsProbabilityMeasure P] in
/-- With no motion to trade, a feasible payoff is almost surely its starting value. -/
private theorem isBrownianPayoff_none {B A : Fin 0 → ℝ≥0 → Ω → ℝ} {c : ℝ} {F : Ω → ℝ}
    (h : IsBrownianPayoff P B A c F) : F =ᵐ[P] fun _ => c := by
  have hbot : elementaryIntegrals (Sum.elim B A) B = ⊥ := by
    refine Submodule.span_eq_bot.2 ?_
    rintro _ ⟨i, -⟩
    exact i.elim0
  have hi : Integrable (fun ω => (F ω - c) ^ 2) P := h.2.1.integrable_sq
  have h0 : ∫ ω, (F ω - c) ^ 2 ∂P = 0 := by
    refine le_antisymm (le_of_forall_pos_lt_add fun ε hε => ?_)
      (integral_nonneg fun _ => sq_nonneg _)
    obtain ⟨I, hI, h1⟩ := h.2.2 ε hε
    rw [hbot, Submodule.mem_bot] at hI
    subst hI
    simpa using h1
  filter_upwards [(integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hi).1 h0] with ω hω
  have : (F ω - c) ^ 2 = 0 := hω
  linarith [pow_eq_zero_iff (two_ne_zero) |>.1 this]

theorem isBrownianPayoff_neg {B A : Fin 0 → ℝ≥0 → Ω → ℝ} :
    ¬ IsBrownianPayoff P B A (1 / 2) (fun _ => 1) := by
  intro h
  obtain ⟨ω, hω⟩ := (isBrownianPayoff_none h).exists
  norm_num at hω

/-- At `D = 2` and `u = 1` the scale `a` is `1`. -/
theorem lik_test : lik 1 (0 : Fin 2 → ℝ) = Real.exp (-1) := by
  norm_num [lik]

theorem lik_neg : lik 1 (0 : Fin 2 → ℝ) ≠ 1 := by
  rw [lik_test]
  exact (Real.exp_lt_one_iff.2 (by norm_num)).ne

theorem likMix_test {D : ℕ} (u : ℝ) (z : Fin D → ℝ) : likMix (Measure.dirac u) z = lik u z :=
  integral_dirac _ _

theorem likMix_neg : likMix (Measure.dirac 1) (0 : Fin 2 → ℝ) ≠ 1 := by
  rw [likMix_test]; exact lik_neg

omit [MeasurableSpace Ω] in
theorem evidence_test {D : ℕ} (B A : Fin D → ℝ≥0 → Ω → ℝ) (ω : Ω) :
    evidence B A 1 ω = (fun i => B i 1 ω) ∧ evidence B A 0 ω = fun i => A i 1 ω := by
  constructor <;> funext i <;> simp [evidence]

omit [MeasurableSpace Ω] in
theorem evidence_neg (B A : Fin 1 → ℝ≥0 → Ω → ℝ) (ω : Ω) (h : A 0 1 ω ≠ B 0 1 ω) :
    evidence B A 0 ω ≠ fun i => B i 1 ω := by
  rw [(evidence_test B A ω).2]
  intro h1
  exact h (congrFun h1 0)

omit [IsProbabilityMeasure P] in
/-- At strength zero the weight is `1`, so the weighted mean is the mean. -/
theorem weightedMean_test {D : ℕ} (B A : Fin D → ℝ≥0 → Ω → ℝ) (ρ : ℝ) (F : Ω → ℝ) :
    weightedMean P B A ρ (Measure.dirac 0) F = ∫ ω, F ω ∂P := by
  simp [weightedMean, likMix_test, lik]

theorem weightedMean_neg {D : ℕ} (B A : Fin D → ℝ≥0 → Ω → ℝ) (ρ : ℝ) :
    weightedMean P B A ρ (Measure.dirac 0) (fun _ => 1) ≠ 0 := by
  rw [weightedMean_test]; simp

omit [IsProbabilityMeasure P] in
private theorem weightedMean_none (B A : Fin 0 → ℝ≥0 → Ω → ℝ) (ρ : ℝ) (π : Measure ℝ)
    [IsProbabilityMeasure π] (F : Ω → ℝ) : weightedMean P B A ρ π F = ∫ ω, F ω ∂P := by
  simp [weightedMean, likMix, lik]

private theorem brownianValue_none (B A : Fin 0 → ℝ≥0 → Ω → ℝ) (ρ : ℝ) {α : ℝ}
    (hα : 0 ≤ α ∧ α ≤ 1) (π : Measure ℝ) [IsProbabilityMeasure π] :
    brownianValue P B A ρ α π = α := by
  have h : ∀ F, IsBrownianPayoff P B A α F → weightedMean P B A ρ π F = α := fun F hF => by
    rw [weightedMean_none, integral_congr_ae (isBrownianPayoff_none hF)]; simp
  have h1 : weightedMean P B A ρ π '' {F | IsBrownianPayoff P B A α F} = {α} := by
    refine Set.eq_singleton_iff_unique_mem.2 ⟨⟨_, isBrownianPayoff_test B A hα, h _
      (isBrownianPayoff_test B A hα)⟩, ?_⟩
    rintro _ ⟨F, hF, rfl⟩
    exact h F hF
  rw [brownianValue, h1, csSup_singleton]

/-- With no motion to trade, the value is the starting capital. -/
theorem brownianValue_test (B A : Fin 0 → ℝ≥0 → Ω → ℝ) (ρ : ℝ) {α : ℝ} (hα : 0 ≤ α ∧ α ≤ 1) :
    brownianValue P B A ρ α (Measure.dirac 1) = α := brownianValue_none B A ρ hα _

theorem brownianValue_neg (B A : Fin 0 → ℝ≥0 → Ω → ℝ) (ρ : ℝ) :
    brownianValue P B A ρ (1 / 2) (Measure.dirac 1) ≠ 1 := by
  rw [brownianValue_test B A ρ (by norm_num)]; norm_num

omit [IsProbabilityMeasure P] in
/-- A point mass has no adaptation gap. -/
theorem adaptationGap_test {D : ℕ} (B A : Fin D → ℝ≥0 → Ω → ℝ) (ρ α u : ℝ) :
    adaptationGap P B A ρ α (Measure.dirac u) = 0 := by
  rw [adaptationGap, integral_dirac, sub_self]

omit [IsProbabilityMeasure P] in
theorem adaptationGap_neg {D : ℕ} (B A : Fin D → ℝ≥0 → Ω → ℝ) (ρ α u : ℝ) :
    adaptationGap P B A ρ α (Measure.dirac u) ≠ 1 := by
  rw [adaptationGap_test]; exact zero_ne_one

private theorem brownianLoss_none (B A : Fin 0 → ℝ≥0 → Ω → ℝ) (ρ : ℝ) :
    brownianLoss P B A ρ (1 / 2) {1} = 0 := by
  have hα : (0 : ℝ) ≤ 1 / 2 ∧ (1 / 2 : ℝ) ≤ 1 := by norm_num
  have h : adaptationGap P B A ρ (1 / 2) '' {π | IsStrengthLaw {1} π} = {0} := by
    refine Set.eq_singleton_iff_unique_mem.2 ⟨⟨_, isStrengthLaw_test, adaptationGap_test ..⟩, ?_⟩
    rintro _ ⟨π, ⟨hπ, -⟩, rfl⟩
    have h1 : ∀ u, brownianValue P B A ρ (1 / 2) (Measure.dirac u) = 1 / 2 := fun u =>
      brownianValue_none B A ρ hα _
    simp_rw [adaptationGap, h1, brownianValue_none B A ρ hα π]
    simp
  rw [brownianLoss, h, csSup_singleton]

theorem brownianLoss_test (B A : Fin 0 → ℝ≥0 → Ω → ℝ) (ρ : ℝ) :
    brownianLoss P B A ρ (1 / 2) {1} = 0 := brownianLoss_none B A ρ

theorem brownianLoss_neg (B A : Fin 0 → ℝ≥0 → Ω → ℝ) (ρ : ℝ) :
    brownianLoss P B A ρ (1 / 2) {1} ≠ 1 := by
  rw [brownianLoss_test]; exact zero_ne_one

end Brownian

end MartingalePowerUnknownTickSizesSynthesis
