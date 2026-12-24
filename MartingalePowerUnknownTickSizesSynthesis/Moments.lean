/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module


public import Mathlib.Algebra.Order.Chebyshev
public import MartingalePowerUnknownTickSizesSynthesis.Match

/-!
# Moments of the signed counts
-/

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace MartingalePowerUnknownTickSizesSynthesis

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators Classical NNReal

variable {R : Finset ℝ} {m n : ℕ} {ν : {r // r ∈ R} → ℝ}

/-- The matches of the last `m` ticks. -/
def mE (m t : ℕ) (x : ℕ → Bool) : ℝ := ∑ s ∈ Finset.Ico (t - m) t, mI m s t x * mS m s x

theorem mU_split (m t : ℕ) (x : ℕ → Bool) : mU m t x = mF m t (t - m) x + mE m t x := by
  unfold mU mF mE
  rw [Finset.range_eq_Ico, Finset.range_eq_Ico, Finset.sum_Ico_consecutive _ (Nat.zero_le _)
    (Nat.sub_le _ _)]

/-- The bound for the mean square of a signed count. -/
def bβ (m n : ℕ) : ℝ := 2 * (1 / 2) ^ m * (n + m ^ 2)

theorem bβ_nonneg (m n : ℕ) : 0 ≤ bβ m n := by unfold bβ; positivity

theorem mE_sq_le (m t : ℕ) (x : ℕ → Bool) :
    mE m t x ^ 2 ≤ m * ∑ s ∈ Finset.Ico (t - m) t, mI m s t x := by
  have h1 := sq_sum_le_card_mul_sum_sq (s := Finset.Ico (t - m) t) (f := fun s => mI m s t x * mS m s x)
  have h2 : ∀ s, (mI m s t x * mS m s x) ^ 2 = mI m s t x := fun s => by
    linear_combination mS m s x * mS m s x * mI_sq m s t x + mI m s t x * mS_sq m s x
  simp only [h2, Nat.card_Ico] at h1
  refine h1.trans (mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ => mI_nonneg _ _ _ _))
  exact_mod_cast (by omega : t - (t - m) ≤ m)

theorem mE_four_le (m t : ℕ) (x : ℕ → Bool) :
    mE m t x ^ 4 ≤ m ^ 3 * ∑ s ∈ Finset.Ico (t - m) t, mI m s t x := by
  have h1 := mE_sq_le m t x
  set T := ∑ s ∈ Finset.Ico (t - m) t, mI m s t x with hS
  have h0 : 0 ≤ T := Finset.sum_nonneg fun _ _ => mI_nonneg _ _ _ _
  have h2 : T ≤ m := by
    calc T ≤ ∑ s ∈ Finset.Ico (t - m) t, (1 : ℝ) := Finset.sum_le_sum fun _ _ => mI_le_one _ _ _ _
      _ = ((t - (t - m) : ℕ) : ℝ) := by simp
      _ ≤ m := by exact_mod_cast (by omega : t - (t - m) ≤ m)
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  calc mE m t x ^ 4 = (mE m t x ^ 2) ^ 2 := by ring
    _ ≤ (m * T) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) h1 2
    _ = m ^ 2 * (T * T) := by ring
    _ ≤ m ^ 2 * (m * T) := by gcongr
    _ = _ := by ring

theorem E0_near_sum (h : IsLaw ν) {t : ℕ} (ht : t ≤ n) :
    E0 ν (fun ω : Rec R m n => ∑ s ∈ Finset.Ico (t - m) t, mI m s t (sig ω)) ≤ m * (1 / 2) ^ m := by
  rw [E0_sum]
  calc _ = ∑ s ∈ Finset.Ico (t - m) t, (1 / 2 : ℝ) ^ m := Finset.sum_congr rfl fun s hs =>
        E0_mI_one h (Finset.mem_Ico.1 hs).2 ht
    _ = ((t - (t - m) : ℕ) : ℝ) * (1 / 2) ^ m := by simp
    _ ≤ m * (1 / 2) ^ m := by
        gcongr
        exact_mod_cast (by omega : t - (t - m) ≤ m)

theorem E0_mE_sq (h : IsLaw ν) {t : ℕ} (ht : t ≤ n) :
    E0 ν (fun ω : Rec R m n => mE m t (sig ω) ^ 2) ≤ (1 / 2) ^ m * m ^ 2 := by
  refine (E0_mono h fun ω => mE_sq_le m t (sig ω)).trans ?_
  rw [E0_mul_left]
  have := mul_le_mul_of_nonneg_left (E0_near_sum (R := R) (m := m) h ht) (Nat.cast_nonneg (α := ℝ) m)
  linarith

theorem E0_mE_four (h : IsLaw ν) {t : ℕ} (ht : t ≤ n) :
    E0 ν (fun ω : Rec R m n => mE m t (sig ω) ^ 4) ≤ (1 / 2) ^ m * m ^ 4 := by
  refine (E0_mono h fun ω => mE_four_le m t (sig ω)).trans ?_
  rw [E0_mul_left]
  have := mul_le_mul_of_nonneg_left (E0_near_sum (R := R) (m := m) h ht)
    (by positivity : (0 : ℝ) ≤ (m : ℝ) ^ 3)
  linarith

/-- The far count has mean square equal to the mean number of far matches. -/
theorem E0_far_sq (h : IsLaw ν) {t : ℕ} (ht : t ≤ n) :
    E0 ν (fun ω : Rec R m n => mF m t (t - m) (sig ω) ^ 2) = (t - m : ℕ) * (1 / 2) ^ m := by
  simp only [mF_sq, E0_sum]
  have : ∀ s ∈ Finset.range (t - m), E0 ν (fun ω : Rec R m n => mI m s t (sig ω) *
      (1 + 2 * (mS m s (sig ω) * mU m s (sig ω)))) = (1 / 2) ^ m := fun s hs => by
    have hs' := Finset.mem_range.1 hs
    have e : ∀ x : ℕ → Bool, mI m s t x * (1 + 2 * (mS m s x * mU m s x)) =
        mI m s t x + 2 * ((mI m s t x * mU m s x) * mS m s x) := fun x => by ring
    simp only [e]
    rw [E0_add, E0_mI_one h (by omega) ht, E0_mul_left,
      E0_mS (F := fun x => mI m s t x * mU m s x) (by omega)
        ((mI_inv (by omega) (by omega)).mul ((mU_dep le_rfl).inv (by omega)))]
    ring
  rw [Finset.sum_congr rfl this]; simp

theorem E0_mU_sq (h : IsLaw ν) {t : ℕ} (ht : t ≤ n) :
    E0 ν (fun ω : Rec R m n => mU m t (sig ω) ^ 2) ≤ bβ m n := by
  have h1 : E0 ν (fun ω : Rec R m n => mU m t (sig ω) ^ 2) ≤
      E0 ν fun ω : Rec R m n => 2 * mF m t (t - m) (sig ω) ^ 2 + 2 * mE m t (sig ω) ^ 2 :=
    E0_mono h fun ω => by
      rw [mU_split]; nlinarith [sq_nonneg (mF m t (t - m) (sig ω) - mE m t (sig ω))]
  rw [E0_add, E0_mul_left, E0_mul_left, E0_far_sq h ht] at h1
  have h2 := E0_mE_sq (R := R) (m := m) h ht
  have h3 : ((t - m : ℕ) : ℝ) ≤ n := by exact_mod_cast (by omega : t - m ≤ n)
  have h4 : (0 : ℝ) < (1 / 2) ^ m := by positivity
  unfold bβ
  nlinarith

/-- The number of far matches of the word at `t`. -/
def mN (m t : ℕ) (x : ℕ → Bool) : ℝ := ∑ s ∈ Finset.range (t - m), mI m s t x

/-- The cross terms in the square of the far count. -/
def mP (m t : ℕ) (x : ℕ → Bool) : ℝ :=
  ∑ s ∈ Finset.range (t - m), mI m s t x * (mS m s x * mU m s x)

theorem far_sq_eq (m t : ℕ) (x : ℕ → Bool) : mF m t (t - m) x ^ 2 = mN m t x + 2 * mP m t x := by
  rw [mF_sq, mN, mP, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun s _ => by ring

theorem mP_dep (m t : ℕ) : DepBelow (t + m) (mP m t) := DepBelow.sum fun s hs => by
  have := Finset.mem_range.1 hs
  exact (mI_dep (by omega) le_rfl).mul ((mS_dep (by omega)).mul (mU_dep (by omega)))

theorem E0_orth_sum (N : ℕ) (X : ℕ → Rec R m n → ℝ)
    (h0 : ∀ s s', s < s' → s' < N → E0 ν (fun ω => X s ω * X s' ω) = 0) :
    E0 ν (fun ω => (∑ t ∈ Finset.range N, X t ω) ^ 2) =
      ∑ t ∈ Finset.range N, E0 ν fun ω => X t ω ^ 2 := by
  induction N with
  | zero => simp [E0]
  | succ N ih =>
    rw [Finset.sum_range_succ, ← ih fun s s' h1 h2 => h0 s s' h1 (by omega)]
    have e : ∀ ω, (∑ t ∈ Finset.range (N + 1), X t ω) ^ 2 = (∑ t ∈ Finset.range N, X t ω) ^ 2 +
        (2 * (∑ t ∈ Finset.range N, X t ω * X N ω) + X N ω ^ 2) := fun ω => by
      rw [Finset.sum_range_succ, ← Finset.sum_mul]; ring
    simp only [e]
    rw [E0_add, E0_add, E0_mul_left, E0_sum,
      Finset.sum_eq_zero fun t ht => h0 t N (Finset.mem_range.1 ht) (Nat.lt_succ_self _)]
    ring

theorem E0_mP_sq (h : IsLaw ν) {t : ℕ} (ht : t ≤ n) :
    E0 ν (fun ω : Rec R m n => mP m t (sig ω) ^ 2) ≤ n * ((1 / 2) ^ m * bβ m n) := by
  unfold mP
  rw [E0_orth_sum]
  · calc _ ≤ ∑ s ∈ Finset.range (t - m), (1 / 2 : ℝ) ^ m * bβ m n := by
          refine Finset.sum_le_sum fun s hs => ?_
          have hs' := Finset.mem_range.1 hs
          have e : ∀ x : ℕ → Bool, (mI m s t x * (mS m s x * mU m s x)) ^ 2 =
              mU m s x ^ 2 * mI m s t x := fun x => by
            linear_combination mS m s x ^ 2 * mU m s x ^ 2 * mI_sq m s t x +
              mU m s x ^ 2 * mI m s t x * mS_sq m s x
          simp only [e]
          rw [E0_mI (F := fun x => mU m s x ^ 2) (by omega) ht fun x y hxy => by
            have q : mU m s x = mU m s y := mU_dep (p := t) (by omega) x y hxy
            simp only [q]]
          exact mul_le_mul_of_nonneg_left (E0_mU_sq h (by omega)) (by positivity)
      _ = (t - m : ℕ) * ((1 / 2 : ℝ) ^ m * bβ m n) := by simp
      _ ≤ _ := by
          have := bβ_nonneg m n
          gcongr
          omega
  · intro s s' hss hs'
    have e : ∀ x : ℕ → Bool, mI m s t x * (mS m s x * mU m s x) *
        (mI m s' t x * (mS m s' x * mU m s' x)) =
        (mI m s t x * (mS m s x * mU m s x) * (mI m s' t x * mU m s' x)) * mS m s' x :=
      fun x => by ring
    simp only [e]
    exact E0_mS (F := fun x => mI m s t x * (mS m s x * mU m s x) * (mI m s' t x * mU m s' x))
      (by omega) (((mI_inv (by omega) (by omega)).mul ((mS_inv (by omega)).mul
        ((mU_dep le_rfl).inv (by omega)))).mul
        ((mI_inv (by omega) (by omega)).mul ((mU_dep le_rfl).inv (by omega))))

/-- The signed sum of all matches. -/
def mR (m k : ℕ) (x : ℕ → Bool) : ℝ := ∑ s ∈ Finset.range k, mS m s x * mU m s x

theorem E0_mR_sq (h : IsLaw ν) {k : ℕ} (hk : k ≤ n) :
    E0 ν (fun ω : Rec R m n => mR m k (sig ω) ^ 2) ≤ n * bβ m n := by
  unfold mR
  rw [E0_orth_sum]
  · calc _ ≤ ∑ s ∈ Finset.range k, bβ m n := by
          refine Finset.sum_le_sum fun s hs => ?_
          have hs' := Finset.mem_range.1 hs
          have e : ∀ x : ℕ → Bool, (mS m s x * mU m s x) ^ 2 = mU m s x ^ 2 := fun x => by
            linear_combination mU m s x ^ 2 * mS_sq m s x
          simp only [e]
          exact E0_mU_sq h (by omega)
      _ = k * bβ m n := by simp
      _ ≤ _ := by
          have := bβ_nonneg m n
          gcongr
  · intro s s' hss hs'
    have e : ∀ x : ℕ → Bool, mS m s x * mU m s x * (mS m s' x * mU m s' x) =
        (mS m s x * mU m s x * mU m s' x) * mS m s' x := fun x => by ring
    simp only [e]
    exact E0_mS (F := fun x => mS m s x * mU m s x * mU m s' x) (by omega)
      (((mS_inv (by omega)).mul ((mU_dep le_rfl).inv (by omega))).mul
        ((mU_dep le_rfl).inv (by omega)))

theorem E0_mP_mul_far (h : IsLaw ν) {t t' : ℕ} (htt : t + m ≤ t') (ht' : t' ≤ n) :
    E0 ν (fun ω : Rec R m n => mP m t (sig ω) * mP m t' (sig ω)) ≤
      (1 / 2) ^ m * (√((1 / 2) ^ m) * (n * bβ m n)) := by
  have e : ∀ x : ℕ → Bool, mP m t x * mP m t' x =
      ∑ s ∈ Finset.range (t' - m), (mP m t x * (mS m s x * mU m s x)) * mI m s t' x := fun x => by
    conv_lhs => rw [mP.eq_def m t', Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => by ring
  simp only [e, E0_sum]
  have h1 : ∀ s ∈ Finset.range (t' - m), E0 ν (fun ω : Rec R m n =>
      (mP m t (sig ω) * (mS m s (sig ω) * mU m s (sig ω))) * mI m s t' (sig ω)) =
      (1 / 2) ^ m * E0 ν fun ω : Rec R m n => mP m t (sig ω) * (mS m s (sig ω) * mU m s (sig ω)) :=
    fun s hs => by
      have := Finset.mem_range.1 hs
      refine E0_mI (F := fun x => mP m t x * (mS m s x * mU m s x)) (by omega) ht' ?_
      have d1 : DepBelow t' (mP m t) := (mP_dep m t).mono htt
      exact d1.mul ((mS_dep (by omega)).mul (mU_dep (by omega)))
  rw [Finset.sum_congr rfl h1, ← Finset.mul_sum, ← E0_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have e2 : ∀ x : ℕ → Bool, ∑ s ∈ Finset.range (t' - m), mP m t x * (mS m s x * mU m s x) =
      mP m t x * mR m (t' - m) x := fun x => by rw [mR, Finset.mul_sum]
  simp only [e2]
  refine (E0_mul_le h _ _).trans ?_
  have hb := bβ_nonneg m n
  calc _ ≤ √(n * ((1 / 2) ^ m * bβ m n)) * √(n * bβ m n) := by
        gcongr
        exacts [E0_mP_sq h (by omega), E0_mR_sq h (by omega)]
    _ = √((1 / 2) ^ m) * (n * bβ m n) := by
        rw [show n * ((1 / 2) ^ m * bβ m n) = (1 / 2 : ℝ) ^ m * (n * bβ m n) by ring,
          Real.sqrt_mul (by positivity), mul_assoc, Real.mul_self_sqrt (by positivity)]

theorem card_band (N t : ℕ) (m : ℕ) :
    ∑ t' ∈ Finset.range N, (if t < t' + m ∧ t' < t + m then (1 : ℝ) else 0) ≤ 2 * m := by
  rw [Finset.sum_boole]
  have h1 : (Finset.range N).filter (fun t' => t < t' + m ∧ t' < t + m) ⊆
      Finset.Ico (t + 1 - m) (t + m) := fun t' ht' => by
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico] at ht' ⊢; omega
  have h2 := Finset.card_le_card h1
  rw [Nat.card_Ico] at h2
  exact_mod_cast (by omega : ((Finset.range N).filter (fun t' => t < t' + m ∧ t' < t + m)).card ≤ 2 * m)

/-- The cross terms are negligible. -/
theorem E0_sum_mP_sq (h : IsLaw ν) {N : ℕ} (hN : N ≤ n) :
    E0 ν (fun ω : Rec R m n => (∑ t ∈ Finset.range N, mP m t (sig ω)) ^ 2) ≤
      n * (2 * m * (n * ((1 / 2) ^ m * bβ m n)) +
        n * ((1 / 2) ^ m * (√((1 / 2) ^ m) * (n * bβ m n)))) := by
  have hb := bβ_nonneg m n
  set a := (n : ℝ) * ((1 / 2) ^ m * bβ m n) with ha
  set b := (1 / 2 : ℝ) ^ m * (√((1 / 2) ^ m) * (n * bβ m n)) with hb'
  have ha0 : 0 ≤ a := by positivity
  have hb0 : 0 ≤ b := by positivity
  refine (E0_sum_sq_le N (fun t (ω : Rec R m n) => mP m t (sig ω))
    (fun t t' => a * (if t < t' + m ∧ t' < t + m then (1 : ℝ) else 0) + b)
    (2 * m * a + n * b) (fun t ht t' ht' => ?_) fun t _ => ?_).trans ?_
  · by_cases hc : t < t' + m ∧ t' < t + m
    · rw [ite_eq_left hc]
      refine (E0_mul_le h _ _).trans ?_
      have h1 : √(E0 ν fun ω : Rec R m n => mP m t (sig ω) ^ 2) ≤ √a :=
        Real.sqrt_le_sqrt (E0_mP_sq h (by omega))
      have h2 : √(E0 ν fun ω : Rec R m n => mP m t' (sig ω) ^ 2) ≤ √a :=
        Real.sqrt_le_sqrt (E0_mP_sq h (by omega))
      calc _ ≤ √a * √a := mul_le_mul h1 h2 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
        _ = a := Real.mul_self_sqrt ha0
        _ ≤ _ := by linarith
    · rw [ite_eq_right hc, mul_zero, zero_add]
      rcases le_or_gt (t + m) t' with h1 | h1
      · exact E0_mP_mul_far h h1 (by omega)
      · simp only [mul_comm (mP m t _)]
        exact E0_mP_mul_far h (by omega) (by omega)
  · rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    have h1 := mul_le_mul_of_nonneg_left (card_band N t m) ha0
    have h2 : ∑ t' ∈ Finset.range N, b ≤ n * b := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      gcongr
    linarith
  · have : (N : ℝ) ≤ n := by exact_mod_cast hN
    gcongr

/-- The centered number of far matches. -/
def mJ (m t : ℕ) (x : ℕ → Bool) : ℝ := ∑ s ∈ Finset.range (t - m), (mI m s t x - (1 / 2) ^ m)

theorem mN_eq (m t : ℕ) (x : ℕ → Bool) : mN m t x = mJ m t x + (t - m : ℕ) * (1 / 2) ^ m := by
  simp [mN, mJ]

theorem E0_mJ_mul (h : IsLaw ν) {t t' : ℕ} (htt : t ≤ t') (ht' : t' ≤ n) :
    E0 ν (fun ω : Rec R m n => mJ m t (sig ω) * mJ m t' (sig ω)) ≤
      n * (1 / 2) ^ m * (1 / 2) ^ (t' - t) := by
  set d : ℝ := (1 / 2) ^ m with hd
  have hd0 : 0 < d := by positivity
  set w := d * (1 / 2) ^ (t' - t) with hw
  have hw0 : 0 < w := by positivity
  simp only [mJ, Finset.sum_mul_sum, E0_sum]
  calc _ ≤ ∑ s ∈ Finset.range (t - m), ∑ s' ∈ Finset.range (t' - m),
        (if s' = s + (t' - t) then w else 0) := by
        refine Finset.sum_le_sum fun s hs => Finset.sum_le_sum fun s' hs' => ?_
        have h1 := Finset.mem_range.1 hs
        have h2 := Finset.mem_range.1 hs'
        have e : ∀ x : ℕ → Bool, (mI m s t x - d) * (mI m s' t' x - d) =
            mI m s t x * mI m s' t' x - (d * mI m s t x + d * mI m s' t' x - d * d) :=
          fun x => by ring
        simp only [← hd, e]
        rw [E0_sub, E0_sub, E0_add, E0_mul_left, E0_mul_left, E0_const h, E0_mI_one h (by omega)
          (by omega), E0_mI_one h (by omega) (by omega)]
        have := E0_pair (R := R) (m := m) (n := n) h (s := s) (s' := s') (t := t) (t' := t')
          (by omega) (by omega) htt ht'
        rw [← hd, ← hw] at this
        linarith
    _ ≤ ∑ s ∈ Finset.range (t - m), w := by
        refine Finset.sum_le_sum fun s _ => ?_
        rw [Finset.sum_ite_eq']
        split_ifs <;> linarith
    _ = (t - m : ℕ) * w := by simp
    _ ≤ n * w := by gcongr; omega
    _ = _ := by rw [hw]; ring

theorem geom_row (N t : ℕ) :
    ∑ t' ∈ Finset.range N, (1 / 2 : ℝ) ^ ((t' - t) + (t - t')) ≤ 4 := by
  have h1 : ∀ t' ∈ Finset.range N, (1 / 2 : ℝ) ^ ((t' - t) + (t - t')) ≤
      (if t ≤ t' then (1 / 2 : ℝ) ^ (t' - t) else 0) + if t' ≤ t then (1 / 2 : ℝ) ^ (t - t') else 0 := by
    intro t' _
    rcases le_total t t' with h | h
    · rw [ite_eq_left h, Nat.sub_eq_zero_of_le h, add_zero]
      have : (0 : ℝ) ≤ if t' ≤ t then (1 / 2 : ℝ) ^ 0 else 0 := by split_ifs <;> norm_num
      linarith
    · rw [ite_eq_left h, Nat.sub_eq_zero_of_le h, zero_add]
      have : (0 : ℝ) ≤ if t ≤ t' then (1 / 2 : ℝ) ^ 0 else 0 := by split_ifs <;> norm_num
      linarith
  refine (Finset.sum_le_sum h1).trans ?_
  rw [Finset.sum_add_distrib]
  have h2 : ∑ t' ∈ Finset.range N, (if t ≤ t' then (1 / 2 : ℝ) ^ (t' - t) else 0) ≤ 2 := by
    rw [← Finset.sum_filter]
    have e : (Finset.range N).filter (fun t' => t ≤ t') = Finset.Ico t N := by
      ext; simp [and_comm]
    rw [e, Finset.sum_Ico_eq_sum_range]
    simp only [Nat.add_sub_cancel_left]
    exact sum_geometric_two_le _
  have h3 : ∑ t' ∈ Finset.range N, (if t' ≤ t then (1 / 2 : ℝ) ^ (t - t') else 0) ≤ 2 := by
    rw [← Finset.sum_filter]
    calc _ ≤ ∑ t' ∈ Finset.range (t + 1), (1 / 2 : ℝ) ^ (t - t') :=
          Finset.sum_le_sum_of_subset_of_nonneg (fun t' ht' => by
            simp only [Finset.mem_filter, Finset.mem_range] at ht' ⊢; omega) fun _ _ _ => by positivity
      _ = ∑ t' ∈ Finset.range (t + 1), (1 / 2 : ℝ) ^ t' := by
          rw [← Finset.sum_range_reflect]
          refine Finset.sum_congr rfl fun j hj => ?_
          have := Finset.mem_range.1 hj
          congr 1; omega
      _ ≤ 2 := sum_geometric_two_le _
  linarith

/-- The number of far matches concentrates at its mean. -/
theorem E0_sum_mJ_sq (h : IsLaw ν) {N : ℕ} (hN : N ≤ n) :
    E0 ν (fun ω : Rec R m n => (∑ t ∈ Finset.range N, mJ m t (sig ω)) ^ 2) ≤
      n * (4 * (n * (1 / 2) ^ m)) := by
  refine (E0_sum_sq_le N (fun t (ω : Rec R m n) => mJ m t (sig ω))
    (fun t t' => n * (1 / 2) ^ m * (1 / 2) ^ ((t' - t) + (t - t')))
    (4 * (n * (1 / 2) ^ m)) (fun t ht t' ht' => ?_) fun t _ => ?_).trans ?_
  · rcases le_total t t' with h1 | h1
    · rw [Nat.sub_eq_zero_of_le h1, add_zero]
      exact E0_mJ_mul h h1 (by omega)
    · rw [Nat.sub_eq_zero_of_le h1, zero_add]
      simp only [mul_comm (mJ m t _)]
      exact E0_mJ_mul h h1 (by omega)
  · rw [← Finset.mul_sum]
    have := mul_le_mul_of_nonneg_left (geom_row N t)
      (by positivity : (0 : ℝ) ≤ n * (1 / 2) ^ m)
    linarith
  · have : (N : ℝ) ≤ n := by exact_mod_cast hN
    gcongr

/-- The fourth moment of a signed count. -/
theorem E0_mU_four (h : IsLaw ν) {t : ℕ} (ht : t ≤ n) :
    E0 ν (fun ω : Rec R m n => mU m t (sig ω) ^ 4) ≤ (1 / 2) ^ m *
      (32 * n + 32 * n * (n * (1 / 2) ^ m) + 64 * (n * bβ m n) + 8 * m ^ 4) := by
  set d : ℝ := (1 / 2) ^ m with hd
  have hd0 : 0 < d := by positivity
  have h1 : E0 ν (fun ω : Rec R m n => mU m t (sig ω) ^ 4) ≤
      E0 ν fun ω : Rec R m n => 32 * (mJ m t (sig ω) * mJ m t (sig ω)) + 32 * (n * d) ^ 2 +
        64 * mP m t (sig ω) ^ 2 + 8 * mE m t (sig ω) ^ 4 := E0_mono h fun ω => by
    set f := mF m t (t - m) (sig ω) with hf
    set e := mE m t (sig ω) with he
    set J := mJ m t (sig ω) with hJ
    set p := mP m t (sig ω) with hp
    have q1 : f ^ 2 = J + (t - m : ℕ) * d + 2 * p := by rw [hf, far_sq_eq, mN_eq]
    have q0 : ((t - m : ℕ) : ℝ) * d ≤ n * d := by gcongr; omega
    have q0' : 0 ≤ ((t - m : ℕ) : ℝ) * d := by positivity
    have q2 : mU m t (sig ω) = f + e := mU_split _ _ _
    have q3 : (f + e) ^ 4 ≤ 8 * f ^ 4 + 8 * e ^ 4 := by
      have r1 : (f + e) ^ 2 ≤ 2 * f ^ 2 + 2 * e ^ 2 := by nlinarith [sq_nonneg (f - e)]
      have r2 : ((f + e) ^ 2) ^ 2 ≤ (2 * f ^ 2 + 2 * e ^ 2) ^ 2 :=
        pow_le_pow_left₀ (sq_nonneg _) r1 2
      nlinarith [sq_nonneg (f ^ 2 - e ^ 2)]
    set c := ((t - m : ℕ) : ℝ) * d with hc
    have q4 : f ^ 4 = (J + c + 2 * p) ^ 2 := by rw [← q1]; ring
    have q5 : c ^ 2 ≤ (n * d) ^ 2 := pow_le_pow_left₀ q0' q0 2
    have q6 : (J + c + 2 * p) ^ 2 ≤ 4 * J ^ 2 + 4 * c ^ 2 + 8 * p ^ 2 := by
      nlinarith [sq_nonneg (J - c), sq_nonneg (J + c - 2 * p)]
    rw [q2]
    nlinarith
  rw [E0_add, E0_add, E0_add, E0_mul_left, E0_mul_left, E0_mul_left, E0_const h] at h1
  have h2 := E0_mJ_mul (R := R) (m := m) h (le_refl t) ht
  have h3 := E0_mP_sq (R := R) (m := m) h ht
  have h4 := E0_mE_four (R := R) (m := m) h ht
  rw [Nat.sub_self, pow_zero, mul_one] at h2
  rw [← hd] at h2 h3 h4
  refine h1.trans ?_
  have e : d * (32 * n + 32 * n * (n * d) + 64 * (n * bβ m n) + 8 * m ^ 4) =
      32 * (n * d) + 32 * (n * d) ^ 2 + 64 * (n * (d * bβ m n)) + 8 * (d * m ^ 4) := by ring
  rw [e]
  gcongr
  rw [E0_mul_left]
  gcongr

end MartingalePowerUnknownTickSizesSynthesis
