/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module


public import MartingalePowerUnknownTickSizesSynthesis.Words

/-!
# Matching words and the running signed counts
-/

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace MartingalePowerUnknownTickSizesSynthesis

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators Classical NNReal

/-- The indicator that the words at `s` and `t` are equal. -/
def mI (m s t : ℕ) (x : ℕ → Bool) : ℝ := if ∀ j < m, x (t + j) = x (s + j) then 1 else 0

/-- The sign of tick `s`. -/
def mS (m s : ℕ) (x : ℕ → Bool) : ℝ := sgn (x (m + s))

/-- The signed count of the matches of the word at `t` among the first `k` ticks. -/
def mF (m t k : ℕ) (x : ℕ → Bool) : ℝ := ∑ s ∈ Finset.range k, mI m s t x * mS m s x

/-- The signed count over all earlier ticks. -/
def mU (m t : ℕ) (x : ℕ → Bool) : ℝ := mF m t t x

theorem mS_sq (m s : ℕ) (x : ℕ → Bool) : mS m s x * mS m s x = 1 := sgn_sq _

theorem mI_01 (m s t : ℕ) (x : ℕ → Bool) : mI m s t x = 0 ∨ mI m s t x = 1 := by
  unfold mI; split_ifs <;> simp

theorem mI_nonneg (m s t : ℕ) (x : ℕ → Bool) : 0 ≤ mI m s t x := by
  rcases mI_01 m s t x with h | h <;> rw [h] <;> norm_num

theorem mI_le_one (m s t : ℕ) (x : ℕ → Bool) : mI m s t x ≤ 1 := by
  rcases mI_01 m s t x with h | h <;> rw [h] <;> norm_num

theorem mI_sq (m s t : ℕ) (x : ℕ → Bool) : mI m s t x * mI m s t x = mI m s t x := by
  rcases mI_01 m s t x with h | h <;> rw [h] <;> norm_num

theorem mI_comp (m r s t : ℕ) (x : ℕ → Bool) :
    mI m r t x * mI m s t x = mI m r s x * mI m s t x := by
  by_cases h : ∀ j < m, x (t + j) = x (s + j)
  · have : (∀ j < m, x (t + j) = x (r + j)) ↔ ∀ j < m, x (s + j) = x (r + j) :=
      forall₂_congr fun j hj => by rw [h j hj]
    simp only [mI, this]
  · simp only [mI, ite_eq_right h, mul_zero]

theorem mF_match (m s t : ℕ) (x : ℕ → Bool) : mF m t s x * mI m s t x = mU m s x * mI m s t x := by
  unfold mU mF
  rw [Finset.sum_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun r _ => by linear_combination mS m r x * mI_comp m r s t x

/-- The square of a signed count, one match at a time. -/
theorem mF_sq (m t k : ℕ) (x : ℕ → Bool) :
    mF m t k x ^ 2 = ∑ s ∈ Finset.range k, mI m s t x * (1 + 2 * (mS m s x * mU m s x)) := by
  induction k with
  | zero => simp [mF]
  | succ k ih =>
    rw [Finset.sum_range_succ, ← ih]
    have h1 : mF m t (k + 1) x = mF m t k x + mI m k t x * mS m k x := Finset.sum_range_succ _ _
    rw [h1]
    have h2 := mF_match m k t x
    have h3 := mI_sq m k t x
    have h4 := mS_sq m k x
    linear_combination 2 * mS m k x * h2 + mS m k x * mS m k x * h3 + mI m k t x * h4

theorem mI_dep {m s t p : ℕ} (hs : s + m ≤ p) (ht : t + m ≤ p) : DepBelow p (mI m s t) :=
  fun x y h => by
    have : (∀ j < m, x (t + j) = x (s + j)) ↔ ∀ j < m, y (t + j) = y (s + j) :=
      forall₂_congr fun j hj => by rw [h (t + j) (by omega), h (s + j) (by omega)]
    simp only [mI, this]

theorem mI_inv {m s t p : ℕ} (hs : p < s ∨ s + m ≤ p) (ht : p < t ∨ t + m ≤ p) :
    Inv p (mI m s t) := Inv.of_eq fun x y h => by
  have : (∀ j < m, x (t + j) = x (s + j)) ↔ ∀ j < m, y (t + j) = y (s + j) :=
    forall₂_congr fun j hj => by rw [h (t + j) (by omega), h (s + j) (by omega)]
  simp only [mI, this]

theorem mS_dep {m s p : ℕ} (hs : m + s < p) : DepBelow p (mS m s) := fun x y h => by
  simp only [mS, h _ hs]

theorem mS_inv {m s p : ℕ} (hs : m + s ≠ p) : Inv p (mS m s) := Inv.of_eq fun x y h => by
  simp only [mS, h _ hs]

theorem mF_dep {m t k p : ℕ} (hk : m + k ≤ p) (ht : t + m ≤ p) : DepBelow p (mF m t k) :=
  fun x y h => Finset.sum_congr rfl fun s hs => by
    have := Finset.mem_range.1 hs
    rw [mI_dep (by omega) ht x y h, mS_dep (by omega) x y h]

theorem mU_dep {m t p : ℕ} (ht : t + m ≤ p) : DepBelow p (mU m t) := mF_dep (by omega) ht

theorem DepBelow.mul {p : ℕ} {F G : (ℕ → Bool) → ℝ} (hF : DepBelow p F) (hG : DepBelow p G) :
    DepBelow p fun x => F x * G x := fun x y h => by simp only [hF x y h, hG x y h]

theorem DepBelow.sum {κ : Type*} {s : Finset κ} {p : ℕ} {F : κ → (ℕ → Bool) → ℝ}
    (hF : ∀ k ∈ s, DepBelow p (F k)) : DepBelow p fun x => ∑ k ∈ s, F k x := fun x y h =>
  Finset.sum_congr rfl fun k hk => hF k hk x y h

variable {R : Finset ℝ} {m n : ℕ} {ν : {r // r ∈ R} → ℝ}

/-- A fresh word matches a given earlier word with probability `2 ^ (-m)`. -/
theorem E0_mI {s t : ℕ} (hst : s < t) (ht : t ≤ n) {F : (ℕ → Bool) → ℝ} (hF : DepBelow t F) :
    E0 ν (fun ω : Rec R m n => F (sig ω) * mI m s t (sig ω)) =
      (1 / 2) ^ m * E0 ν fun ω : Rec R m n => F (sig ω) :=
  E0_match m (by omega) (fun j _ => hF.inv (by omega)) (a := fun j x => x (s + j))
    fun j k _ _ => inv_coord (by omega)

theorem E0_mI_one (h : IsLaw ν) {s t : ℕ} (hst : s < t) (ht : t ≤ n) :
    E0 ν (fun ω : Rec R m n => mI m s t (sig ω)) = (1 / 2) ^ m := by
  have := E0_mI (R := R) (ν := ν) (m := m) hst ht (F := fun _ => 1) fun _ _ _ => rfl
  simpa [E0_const h] using this

theorem E0_mS {s : ℕ} (hs : s < n) {F : (ℕ → Bool) → ℝ} (hF : Inv (m + s) F) :
    E0 ν (fun ω : Rec R m n => F (sig ω) * mS m s (sig ω)) = 0 :=
  E0_sgn_zero (by omega) hF

/-- Let the two words of each pair be more than `m` ticks apart. The chance that both pairs match is
at most the product of the two chances, plus an extra term if the second pair is the first one moved
to the right. -/
theorem E0_pair (h : IsLaw ν) {s s' t t' : ℕ} (hs : s + m < t) (hs' : s' + m < t') (htt : t ≤ t')
    (ht' : t' ≤ n) : E0 ν (fun ω : Rec R m n => mI m s t (sig ω) * mI m s' t' (sig ω)) ≤
      (1 / 2) ^ m * (1 / 2) ^ m +
        if s' = s + (t' - t) then (1 / 2) ^ m * (1 / 2) ^ (t' - t) else 0 := by
  have hpos : (0 : ℝ) ≤ if s' = s + (t' - t) then (1 / 2) ^ m * (1 / 2) ^ (t' - t) else 0 := by
    split_ifs <;> positivity
  rcases le_or_gt (t + m) t' with hg | hg
  · rw [E0_mI (by omega) ht' (mI_dep (by omega) hg), E0_mI_one h (by omega) (by omega)]
    linarith
  obtain ⟨g, rfl⟩ : ∃ g, t' = t + g := ⟨t' - t, by omega⟩
  have hgm : g < m := by omega
  simp only [Nat.add_sub_cancel_left] at hpos ⊢
  -- split the second match at the end of the first word
  set F1 : (ℕ → Bool) → ℝ := fun x => if ∀ j < m - g, x (t + g + j) = x (s' + j) then 1 else 0
    with hF1
  set F2 : (ℕ → Bool) → ℝ := fun x => if ∀ j < m - g, x (s + g + j) = x (s' + j) then 1 else 0
    with hF2
  have e1 : ∀ x : ℕ → Bool, mI m s t x * mI m s' (t + g) x = (mI m s t x * F1 x) *
      if ∀ j < g, x (t + m + j) = x (s' + (m - g) + j) then 1 else 0 := fun x => by
    rw [mul_assoc]
    congr 1
    have : (∀ j < m, x (t + g + j) = x (s' + j)) ↔ (∀ j < m - g, x (t + g + j) = x (s' + j)) ∧
        ∀ j < g, x (t + m + j) = x (s' + (m - g) + j) := by
      constructor
      · intro H
        refine ⟨fun j hj => H j (by omega), fun j hj => ?_⟩
        have := H (m - g + j) (by omega)
        rwa [show t + g + (m - g + j) = t + m + j by omega,
          show s' + (m - g + j) = s' + (m - g) + j by omega] at this
      · rintro ⟨H1, H2⟩ j hj
        by_cases hj' : j < m - g
        · exact H1 j hj'
        · have := H2 (j - (m - g)) (by omega)
          rwa [show t + m + (j - (m - g)) = t + g + j by omega,
            show s' + (m - g) + (j - (m - g)) = s' + j by omega] at this
    simp only [mI, hF1, this]
    split_ifs <;> simp_all
  have e2 : ∀ x : ℕ → Bool, mI m s t x * F1 x = F2 x * mI m s t x := fun x => by
    by_cases H : ∀ j < m, x (t + j) = x (s + j)
    · have : (∀ j < m - g, x (t + g + j) = x (s' + j)) ↔
          ∀ j < m - g, x (s + g + j) = x (s' + j) := forall₂_congr fun j hj => by
        have := H (g + j) (by omega)
        rw [show t + (g + j) = t + g + j by omega, show s + (g + j) = s + g + j by omega] at this
        rw [this]
      simp only [hF1, hF2, this]; ring
    · simp only [mI, ite_eq_right H]; ring
  have dF2 : DepBelow t F2 := fun x y hxy => by
    have : (∀ j < m - g, x (s + g + j) = x (s' + j)) ↔
        ∀ j < m - g, y (s + g + j) = y (s' + j) := forall₂_congr fun j hj => by
      rw [hxy (s + g + j) (by omega), hxy (s' + j) (by omega)]
    simp only [hF2, this]
  have dF1 : DepBelow (t + m) fun x => mI m s t x * F1 x := fun x y hxy => by
    have q1 : mI m s t x = mI m s t y := mI_dep (p := t + m) (by omega) le_rfl x y hxy
    have q2 : F2 x = F2 y := dF2 x y fun q hq => hxy q (by omega)
    change mI m s t x * F1 x = mI m s t y * F1 y
    rw [e2 x, e2 y, q1, q2]
  have s1 : E0 ν (fun ω : Rec R m n => mI m s t (sig ω) * mI m s' (t + g) (sig ω)) =
      (1 / 2) ^ g * ((1 / 2) ^ m * E0 ν fun ω : Rec R m n => F2 (sig ω)) := by
    simp only [e1]
    rw [E0_match g (by omega) (F := fun x => mI m s t x * F1 x) (fun j _ => dF1.inv (by omega))
      (a := fun j x => x (s' + (m - g) + j)) fun j k _ _ => inv_coord (by omega)]
    simp only [e2]
    rw [E0_mI (by omega) (by omega) dF2]
  rw [s1]
  by_cases hcase : s' = s + g
  · have h1 : E0 ν (fun ω : Rec R m n => F2 (sig ω)) ≤ 1 := by
      rw [← E0_const (m := m) (n := n) h 1]
      exact E0_mono h fun ω => by simp only [hF2]; split_ifs <;> norm_num
    rw [ite_eq_left hcase]
    have h2 : (0 : ℝ) ≤ (1 / 2) ^ m * (1 / 2) ^ g := by positivity
    have h3 : (0 : ℝ) ≤ (1 / 2) ^ m * (1 / 2) ^ m := by positivity
    nlinarith
  · have h1 : E0 ν (fun ω : Rec R m n => F2 (sig ω)) = (1 / 2) ^ (m - g) := by
      rcases Nat.lt_or_gt_of_ne hcase with hlt | hgt
      · have := E0_match (R := R) (ν := ν) (n := n) (m := m) (m - g) (p := s + g) (by omega)
          (F := fun _ => 1) (fun _ _ _ => rfl) (a := fun j x => x (s' + j))
          fun j k _ _ => inv_coord (by omega)
        simpa [E0_const h, hF2] using this
      · have := E0_match (R := R) (ν := ν) (n := n) (m := m) (m - g) (p := s') (by omega)
          (F := fun _ => 1) (fun _ _ _ => rfl) (a := fun j x => x (s + g + j))
          fun j k _ _ => inv_coord (by omega)
        simpa [E0_const h, hF2, eq_comm] using this
    rw [h1, ite_eq_right hcase, add_zero]
    have : (1 / 2 : ℝ) ^ g * (1 / 2) ^ (m - g) = (1 / 2) ^ m := by
      rw [← pow_add]; congr 1; omega
    exact le_of_eq (by linear_combination (1 / 2 : ℝ) ^ m * this)

/-- A bound for the second moment of a sum by a bound for the row sums of the product moments
`E0 (X t * X t')`. -/
theorem E0_sum_sq_le (N : ℕ) (X : ℕ → Rec R m n → ℝ) (κ : ℕ → ℕ → ℝ) (C : ℝ)
    (h1 : ∀ t < N, ∀ t' < N, E0 ν (fun ω => X t ω * X t' ω) ≤ κ t t')
    (h2 : ∀ t < N, ∑ t' ∈ Finset.range N, κ t t' ≤ C) :
    E0 ν (fun ω => (∑ t ∈ Finset.range N, X t ω) ^ 2) ≤ N * C := by
  have e : ∀ ω, (∑ t ∈ Finset.range N, X t ω) ^ 2 =
      ∑ t ∈ Finset.range N, ∑ t' ∈ Finset.range N, X t ω * X t' ω := fun ω => by
    rw [sq, Finset.sum_mul_sum]
  simp only [e, E0_sum]
  calc _ ≤ ∑ t ∈ Finset.range N, C := Finset.sum_le_sum fun t ht =>
        (Finset.sum_le_sum fun t' ht' => h1 t (Finset.mem_range.1 ht) t' (Finset.mem_range.1 ht')).trans
          (h2 t (Finset.mem_range.1 ht))
    _ = N * C := by simp

end MartingalePowerUnknownTickSizesSynthesis
