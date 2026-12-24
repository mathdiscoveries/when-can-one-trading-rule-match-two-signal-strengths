/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module


public import MartingalePowerUnknownTickSizesSynthesis.Grid
public import MartingalePowerUnknownTickSizesSynthesis.ScorePair

/-!
# Fair signs: flipping one sign, and the chance that two words match
-/

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace MartingalePowerUnknownTickSizesSynthesis

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators Classical NNReal

variable {R : Finset ℝ} {m n : ℕ} {ν : {r // r ∈ R} → ℝ}

/-- Flip the entry `p` of a sign sequence. -/
def flp (p : ℕ) (x : ℕ → Bool) (k : ℕ) : Bool := if k = p then !x k else x k

/-- Flip the sign number `p` of a record. -/
def flR (p : ℕ) (ω : Rec R m n) : Rec R m n :=
  (fun k => if k.val = p then !ω.1 k else ω.1 k,
    fun t => ((ω.2 t).1, if m + t.val = p then !(ω.2 t).2 else (ω.2 t).2))

theorem flR_flR (p : ℕ) (ω : Rec R m n) : flR p (flR p ω) = ω := by
  refine Prod.ext (funext fun k => ?_) (funext fun t => Prod.ext rfl ?_)
  · simp only [flR]; split_ifs <;> simp
  · simp only [flR]; split_ifs <;> simp

theorem sig_flR {p : ℕ} (hp : p < m + n) (ω : Rec R m n) : sig (flR p ω) = flp p (sig ω) := by
  funext k
  unfold sig flp flR
  by_cases h1 : k < m
  · simp only [h1, dite_true]
  · simp only [h1, dite_false]
    by_cases h2 : k - m < n
    · simp only [h2, dite_true]
      have h3 : m + (k - m) = k := by omega
      simp only [h3]
    · simp only [h2, dite_false]
      rw [ite_eq_right (by omega)]

/-- Flipping one sign does not change means under fair signs. -/
theorem E0_flip {p : ℕ} (hp : p < m + n) (F : (ℕ → Bool) → ℝ) :
    E0 ν (fun ω : Rec R m n => F (flp p (sig ω))) = E0 ν fun ω : Rec R m n => F (sig ω) := by
  unfold E0
  refine (Equiv.sum_comp (Function.Involutive.toPerm (flR p) (flR_flR p))
    (fun ω : Rec R m n => p0 ν ω * F (sig ω))).symm.trans ?_ |>.symm
  refine Finset.sum_congr rfl fun ω _ => ?_
  change p0 ν (flR p ω) * F (sig (flR p ω)) = _
  rw [sig_flR hp]
  rfl

/-- `F` does not depend on entry `p`. -/
def Inv {β : Type*} (p : ℕ) (F : (ℕ → Bool) → β) : Prop := ∀ x, F (flp p x) = F x

theorem Inv.of_eq {β : Type*} {p : ℕ} {F : (ℕ → Bool) → β}
    (h : ∀ x y : ℕ → Bool, (∀ q, q ≠ p → x q = y q) → F x = F y) : Inv p F := fun x =>
  h _ _ fun q hq => by simp [flp, hq]

theorem DepBelow.inv {p q : ℕ} {F : (ℕ → Bool) → ℝ} (hF : DepBelow p F) (hq : p ≤ q) : Inv q F :=
  Inv.of_eq fun x y h => hF x y fun r hr => h r (by omega)

theorem Inv.mul {p : ℕ} {F G : (ℕ → Bool) → ℝ} (hF : Inv p F) (hG : Inv p G) :
    Inv p fun x => F x * G x := fun x => by simp only [hF x, hG x]

theorem Inv.sum {κ : Type*} {s : Finset κ} {p : ℕ} {F : κ → (ℕ → Bool) → ℝ}
    (hF : ∀ k ∈ s, Inv p (F k)) : Inv p fun x => ∑ k ∈ s, F k x := fun x =>
  Finset.sum_congr rfl fun k hk => hF k hk x

theorem inv_coord {p q : ℕ} (h : q ≠ p) : Inv p fun x => x q := fun x => by simp [flp, h]

/-- A fair sign that the other factor does not see has mean zero. -/
theorem E0_sgn_zero {p : ℕ} (hp : p < m + n) {F : (ℕ → Bool) → ℝ} (hF : Inv p F) :
    E0 ν (fun ω : Rec R m n => F (sig ω) * sgn (sig ω p)) = 0 := by
  have h := E0_flip (R := R) (m := m) (n := n) (ν := ν) hp fun x => F x * sgn (x p)
  have h2 : ∀ x : ℕ → Bool, F (flp p x) * sgn (flp p x p) = -(F x * sgn (x p)) := fun x => by
    rw [hF x]
    have : sgn (flp p x p) = -sgn (x p) := by cases h : x p <;> simp [flp, sgn, h]
    rw [this]; ring
  simp only [h2, E0_neg] at h
  linarith

/-- A fair sign equals an independent target with probability one half. -/
theorem E0_half {p : ℕ} (hp : p < m + n) {F : (ℕ → Bool) → ℝ} (hF : Inv p F)
    {a : (ℕ → Bool) → Bool} (ha : Inv p a) :
    E0 ν (fun ω : Rec R m n => F (sig ω) * if sig ω p = a (sig ω) then 1 else 0) =
      1 / 2 * E0 ν fun ω : Rec R m n => F (sig ω) := by
  have h := E0_flip (R := R) (m := m) (n := n) (ν := ν) hp
    fun x => F x * if x p = a x then (1 : ℝ) else 0
  have h2 : ∀ x : ℕ → Bool, (F (flp p x) * if flp p x p = a (flp p x) then (1 : ℝ) else 0) =
      F x - F x * if x p = a x then (1 : ℝ) else 0 := fun x => by
    rw [hF x, ha x]
    cases h : x p <;> cases h' : a x <;> simp [flp, h]
  simp only [h2, E0_sub] at h
  linarith

/-- `ℓ` consecutive fair signs hit their targets with probability `2 ^ (-ℓ)`, independently of
everything that does not see them. Each target may look at the earlier signs of the block. -/
theorem E0_match (ℓ : ℕ) {p : ℕ} (hp : p + ℓ ≤ m + n) {F : (ℕ → Bool) → ℝ}
    (hF : ∀ j < ℓ, Inv (p + j) F) {a : ℕ → (ℕ → Bool) → Bool}
    (ha : ∀ j k, j ≤ k → k < ℓ → Inv (p + k) (a j)) :
    E0 ν (fun ω : Rec R m n => F (sig ω) * if ∀ j < ℓ, sig ω (p + j) = a j (sig ω) then 1 else 0) =
      (1 / 2) ^ ℓ * E0 ν fun ω : Rec R m n => F (sig ω) := by
  induction ℓ with
  | zero => simp
  | succ ℓ ih =>
    have h1 : ∀ x : ℕ → Bool, (F x * if ∀ j < ℓ + 1, x (p + j) = a j x then (1 : ℝ) else 0) =
        (F x * if ∀ j < ℓ, x (p + j) = a j x then (1 : ℝ) else 0) *
          if x (p + ℓ) = a ℓ x then 1 else 0 := fun x => by
      by_cases hA : ∀ j < ℓ, x (p + j) = a j x
      · by_cases hB : x (p + ℓ) = a ℓ x
        · have : ∀ j < ℓ + 1, x (p + j) = a j x := fun j hj => by
            rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h | rfl
            exacts [hA j h, hB]
          rw [ite_eq_left this, ite_eq_left hA, ite_eq_left hB, mul_one, mul_one]
        · have : ¬∀ j < ℓ + 1, x (p + j) = a j x := fun h => hB (h ℓ (Nat.lt_succ_self _))
          rw [ite_eq_right this, ite_eq_right hB]; ring
      · have : ¬∀ j < ℓ + 1, x (p + j) = a j x := fun h =>
          hA fun j hj => h j (hj.trans (Nat.lt_succ_self _))
        rw [ite_eq_right this, ite_eq_right hA]; ring
    simp only [h1]
    rw [E0_half (F := fun x => F x * if ∀ j < ℓ, x (p + j) = a j x then (1 : ℝ) else 0)
      (by omega) ?_ (ha ℓ ℓ le_rfl (Nat.lt_succ_self _)),
      ih (by omega) (fun j hj => hF j (hj.trans (Nat.lt_succ_self _)))
        (fun j k hjk hk => ha j k hjk (hk.trans (Nat.lt_succ_self _)))]
    · rw [pow_succ]; ring
    · intro x
      have h2 : (∀ j < ℓ, flp (p + ℓ) x (p + j) = a j (flp (p + ℓ) x)) ↔
          ∀ j < ℓ, x (p + j) = a j x := by
        refine forall₂_congr fun j hj => ?_
        have h3 : flp (p + ℓ) x (p + j) = x (p + j) := inv_coord (by omega) x
        rw [ha j ℓ hj.le (Nat.lt_succ_self _) x, h3]
      simp only [hF ℓ (Nat.lt_succ_self _) x, h2]

/-- A mean of a function of the signs does not depend on the law of the magnitudes. -/
theorem E0_sig_eq {ν' : {r // r ∈ R} → ℝ} (h : IsLaw ν) (h' : IsLaw ν')
    (F : (ℕ → Bool) → ℝ) :
    E0 ν (fun ω : Rec R m n => F (sig ω)) = E0 ν' fun ω : Rec R m n => F (sig ω) := by
  have key : ∀ μ : {r // r ∈ R} → ℝ, IsLaw μ → E0 μ (fun ω : Rec R m n => F (sig ω)) =
      ∑ x : Fin m → Bool, ∑ y : Fin n → Bool, (1 / 2) ^ m * (1 / 2) ^ n *
        F fun k => if h : k < m then x ⟨k, h⟩ else if h' : k - m < n then y ⟨k - m, h'⟩ else true :=
      fun μ hμ => by
    unfold E0
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Equiv.sum_comp (Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => {r // r ∈ R})
      (fun _ => Bool)).symm, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    have h1 : ∀ z : Fin n → {r // r ∈ R}, p0 μ (((x, (Equiv.arrowProdEquivProdArrow (Fin n)
        (fun _ => {r // r ∈ R}) (fun _ => Bool)).symm (z, y)) : Rec R m n)) *
        F (sig ((x, (Equiv.arrowProdEquivProdArrow (Fin n)
          (fun _ => {r // r ∈ R}) (fun _ => Bool)).symm (z, y)) : Rec R m n)) =
        (∏ t, μ (z t)) * ((1 / 2) ^ m * (1 / 2) ^ n * F fun k => if h : k < m then x ⟨k, h⟩ else
          if h' : k - m < n then y ⟨k - m, h'⟩ else true) := fun z => by
      have h2 : p0 μ (((x, (Equiv.arrowProdEquivProdArrow (Fin n)
        (fun _ => {r // r ∈ R}) (fun _ => Bool)).symm (z, y)) : Rec R m n)) =
        (1 / 2) ^ m * ((∏ t, μ (z t)) * (1 / 2) ^ n) := by
        unfold p0
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        rfl
      rw [h2]
      have h3 : sig ((x, (Equiv.arrowProdEquivProdArrow (Fin n)
          (fun _ => {r // r ∈ R}) (fun _ => Bool)).symm (z, y)) : Rec R m n) =
          fun k => if h : k < m then x ⟨k, h⟩ else if h' : k - m < n then y ⟨k - m, h'⟩ else true := by
        funext k; rfl
      rw [h3]; ring
    rw [Finset.sum_congr rfl fun z _ => h1 z, ← Finset.sum_mul, sum_prod_const μ hμ.2, one_mul]
  rw [key ν h, key ν' h']

end MartingalePowerUnknownTickSizesSynthesis
