/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module


public import MartingalePowerUnknownTickSizesSynthesis.Ref
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Sums of predictable stakes under the reference law

A stake on tick `j` is a function `X j ω e` of the past `ω` and of the outcome `e` of the tick, with
conditional mean zero. This file bounds the exponential moments and the characteristic function of
sums of such stakes.
-/

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace MartingalePowerUnknownTickSizesSynthesis

open Filter Topology
open scoped BigOperators Classical NNReal

variable {R : Finset ℝ} {m n : ℕ}

/-- The outcome of one tick: a magnitude and a sign. -/
abbrev Tk (R : Finset ℝ) : Type := {r // r ∈ R} × Bool

/-- The gain of the stake `X` on tick `j`, zero beyond the horizon. -/
def atk (X : ℕ → Rec R m n → Tk R → ℝ) (j : ℕ) (ω : Rec R m n) : ℝ :=
  if h : j < n then X j ω (ω.2 ⟨j, h⟩) else 0

/-- The gain of the stakes `X` over the ticks before `k`. -/
def gains (X : ℕ → Rec R m n → Tk R → ℝ) (k : ℕ) (ω : Rec R m n) : ℝ :=
  ∑ j ∈ Finset.range k, atk X j ω

/-- Stakes decided before their tick. -/
def Pred (X : ℕ → Rec R m n → Tk R → ℝ) : Prop := ∀ j e, PastDep j fun ω => X j ω e

theorem atk_pastDep {X : ℕ → Rec R m n → Tk R → ℝ} (hX : Pred X) (j : ℕ) :
    PastDep (j + 1) (atk X j) := fun ω ω' h => by
  unfold atk
  split_ifs with hj
  · rw [h.2 ⟨j, hj⟩ (Nat.lt_succ_self j)]
    exact hX j _ ω ω' (h.mono (Nat.le_succ j))
  · rfl

theorem PastDep.sum {κ : Type*} {s : Finset κ} {t : ℕ} {f : κ → Rec R m n → ℝ}
    (hf : ∀ k ∈ s, PastDep t (f k)) : PastDep t fun ω => ∑ k ∈ s, f k ω :=
  fun ω ω' h => Finset.sum_congr rfl fun k hk => hf k hk ω ω' h

theorem gains_pastDep {X : ℕ → Rec R m n → Tk R → ℝ} (hX : Pred X) (k : ℕ) :
    PastDep k (gains X k) :=
  PastDep.sum fun j hj => (atk_pastDep hX j).mono (Finset.mem_range.1 hj)

theorem gains_succ (X : ℕ → Rec R m n → Tk R → ℝ) (k : ℕ) (ω : Rec R m n) :
    gains X (k + 1) ω = gains X k ω + atk X k ω := Finset.sum_range_succ _ _

theorem gains_eq_univ (X : ℕ → Rec R m n → Tk R → ℝ) (k : ℕ) (ω : Rec R m n) :
    gains X k ω = ∑ t : Fin n, if t.val < k then X t ω (ω.2 t) else 0 := by
  have h1 : ∑ t : Fin n, (if t.val < k then X t ω (ω.2 t) else 0) =
      ∑ t : Fin n, (fun j => if j < k then atk X j ω else 0) t.val :=
    Finset.sum_congr rfl fun t _ => by simp [atk]
  rw [h1, Fin.sum_univ_eq_sum_range (fun j => if j < k then atk X j ω else 0) n, gains]
  rcases le_total k n with hk | hk
  · rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext j; simp only [Finset.mem_range, Finset.mem_filter]; omega
  · rw [← Finset.sum_subset (Finset.range_mono hk) fun j _ hj => by
      rw [Finset.mem_range] at hj; simp [atk, hj]]
    exact Finset.sum_congr rfl fun j hj => by
      rw [Finset.mem_range] at hj; rw [ite_eq_left (hj.trans_le hk)]

/-- The conditional second moment of the stake on tick `j`. -/
def cvar (ν : {r // r ∈ R} → ℝ) (X : ℕ → Rec R m n → Tk R → ℝ) (j : ℕ) (ω : Rec R m n) : ℝ :=
  E1 ν fun e => X j ω e ^ 2

/-- The sum of the conditional second moments before tick `k`. -/
def qv (ν : {r // r ∈ R} → ℝ) (X : ℕ → Rec R m n → Tk R → ℝ) (k : ℕ) (ω : Rec R m n) : ℝ :=
  ∑ j ∈ Finset.range k, cvar ν X j ω

variable {ν : {r // r ∈ R} → ℝ} {X : ℕ → Rec R m n → Tk R → ℝ}

theorem cvar_pastDep (hX : Pred X) (j : ℕ) : PastDep j (cvar ν X j) := fun ω ω' h => by
  unfold cvar
  congr 1
  funext e
  have := hX j e ω ω' h
  simp only at this
  rw [this]

theorem cvar_nonneg (h : IsLaw ν) (j : ℕ) (ω : Rec R m n) : 0 ≤ cvar ν X j ω := by
  have := E1_mono h (φ := fun _ => 0) (ψ := fun e => X j ω e ^ 2) fun e => sq_nonneg _
  rwa [E1_const h] at this

theorem qv_pastDep (hX : Pred X) (k : ℕ) : PastDep k (qv ν X k) :=
  PastDep.sum fun j hj => (cvar_pastDep hX j).mono (Finset.mem_range.1 hj).le

theorem qv_nonneg (h : IsLaw ν) (k : ℕ) (ω : Rec R m n) : 0 ≤ qv ν X k ω :=
  Finset.sum_nonneg fun j _ => cvar_nonneg h j ω

theorem qv_mono (h : IsLaw ν) {j k : ℕ} (hjk : j ≤ k) (ω : Rec R m n) : qv ν X j ω ≤ qv ν X k ω :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hjk) fun i _ _ => cvar_nonneg h i ω

/-- One step: a function of the past and of the current gain is averaged over the tick. -/
theorem E0_step (h : IsLaw ν) (hX : Pred X) {j : ℕ} (hj : j < n) {g : Rec R m n → ℝ}
    (hg : PastDep j g) (Ψ : ℝ → ℝ → ℝ) :
    E0 ν (fun ω => Ψ (g ω) (atk X j ω)) = E0 ν fun ω => E1 ν fun e => Ψ (g ω) (X j ω e) := by
  rw [E0_resample h _ ⟨j, hj⟩]
  refine E0_congr fun ω => ?_
  congr 1
  funext e
  rw [hg.upd (t := ⟨j, hj⟩) le_rfl]
  congr 1
  simp only [atk, hj, dite_true, upd_same]
  exact (hX j e).upd (t := ⟨j, hj⟩) le_rfl ω e

/-- The gain on a stake with conditional mean zero is uncorrelated with the past. -/
theorem E0_mul_atk (h : IsLaw ν) (hX : Pred X) (h0 : ∀ j ω, E1 ν (X j ω) = 0) (j : ℕ)
    {g : Rec R m n → ℝ} (hg : PastDep j g) : E0 ν (fun ω => g ω * atk X j ω) = 0 := by
  by_cases hj : j < n
  · rw [E0_step h hX hj hg fun x y => x * y]
    refine (E0_congr fun ω => ?_).trans (E0_const h 0)
    rw [E1_mul_left, h0, mul_zero]
  · refine (E0_congr fun ω => ?_).trans (E0_const h 0)
    simp [atk, hj]

theorem E0_gains (h : IsLaw ν) (hX : Pred X) (h0 : ∀ j ω, E1 ν (X j ω) = 0) (k : ℕ) :
    E0 ν (gains X k) = 0 := by
  unfold gains
  rw [E0_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  have := E0_mul_atk h hX h0 j (g := fun _ => 1) fun _ _ _ => rfl
  simpa using this

/-- The second moment of the total gain. -/
theorem E0_gains_sq (h : IsLaw ν) (hX : Pred X) (h0 : ∀ j ω, E1 ν (X j ω) = 0) {k : ℕ}
    (hk : k ≤ n) : E0 ν (fun ω => gains X k ω ^ 2) = E0 ν (qv ν X k) := by
  induction k with
  | zero =>
    have : E0 ν (qv ν X 0) = 0 := by
      rw [← E0_const (m := m) (n := n) h 0]; exact E0_congr fun ω => by simp [qv]
    rw [this]
    simp [gains, E0_const h]
  | succ k ih =>
    have e1 : ∀ ω, gains X (k + 1) ω ^ 2 =
        gains X k ω ^ 2 + 2 * gains X k ω * atk X k ω + atk X k ω ^ 2 := fun ω => by
      rw [gains_succ]; ring
    have e2 : ∀ ω, qv ν X (k + 1) ω = qv ν X k ω + cvar ν X k ω := fun ω =>
      Finset.sum_range_succ _ _
    rw [E0_congr e1, E0_congr e2, E0_add, E0_add, E0_add, ih (Nat.le_of_succ_le hk),
      E0_mul_atk h hX h0 k (g := fun ω => 2 * gains X k ω) fun ω ω' hs => by
        simp only [gains_pastDep hX k ω ω' hs], add_zero]
    congr 1
    exact E0_step h hX (Nat.lt_of_succ_le hk) (g := fun _ => 0) (fun _ _ _ => rfl) fun _ y => y ^ 2

/-- Exponential moments of the total gain. -/
theorem E0_exp_gains_le (h : IsLaw ν) (hX : Pred X) (h0 : ∀ j ω, E1 ν (X j ω) = 0)
    (h1 : ∀ j ω e, |X j ω e| ≤ 1) {Q : ℝ} (hQ : ∀ ω, qv ν X n ω ≤ Q) :
    E0 ν (fun ω => Real.exp (gains X n ω)) ≤ Real.exp Q := by
  have key : ∀ k ≤ n, E0 ν (fun ω => Real.exp (gains X k ω - qv ν X k ω)) ≤ 1 := by
    intro k
    induction k with
    | zero => intro _; simp [gains, qv, E0_const h]
    | succ k ih =>
      intro hk
      refine le_trans ?_ (ih (Nat.le_of_succ_le hk))
      have e1 : ∀ ω, Real.exp (gains X (k + 1) ω - qv ν X (k + 1) ω) =
          Real.exp (gains X k ω - qv ν X (k + 1) ω) * Real.exp (atk X k ω) := fun ω => by
        rw [← Real.exp_add, gains_succ]; ring_nf
      have hp : PastDep k fun ω => Real.exp (gains X k ω - qv ν X (k + 1) ω) := fun ω ω' hs => by
        simp only [gains_pastDep hX k ω ω' hs, qv, Finset.sum_range_succ]
        rw [cvar_pastDep hX k ω ω' hs, qv_pastDep hX k ω ω' hs |> fun h => (show
          ∑ j ∈ Finset.range k, cvar ν X j ω = ∑ j ∈ Finset.range k, cvar ν X j ω' from h)]
      rw [E0_congr e1, E0_step h hX (Nat.lt_of_succ_le hk) hp fun x y => x * Real.exp y]
      refine E0_mono h fun ω => ?_
      rw [E1_mul_left]
      have h2 : E1 ν (fun e => Real.exp (X k ω e)) ≤ Real.exp (cvar ν X k ω) := by
        have h3 : E1 ν (fun e => Real.exp (X k ω e)) ≤ E1 ν fun e => 1 + (X k ω e + X k ω e ^ 2) :=
          E1_mono h fun e => by
            have := abs_le.1 (Real.abs_exp_sub_one_sub_id_le (h1 k ω e))
            linarith [this.2]
        rw [E1_add, E1_add, E1_const h, h0, zero_add] at h3
        linarith [Real.add_one_le_exp (cvar ν X k ω), show E1 ν (fun e => X k ω e ^ 2) =
          cvar ν X k ω from rfl]
      calc _ ≤ Real.exp (gains X k ω - qv ν X (k + 1) ω) * Real.exp (cvar ν X k ω) :=
            mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
        _ = _ := by
            rw [← Real.exp_add]
            simp only [qv, Finset.sum_range_succ]; ring_nf
  have h3 : ∀ ω, Real.exp (gains X n ω) ≤ Real.exp Q * Real.exp (gains X n ω - qv ν X n ω) :=
    fun ω => by
      rw [← Real.exp_add, Real.exp_le_exp]; linarith [hQ ω]
  refine (E0_mono h h3).trans ?_
  rw [E0_mul_left]
  exact mul_le_of_le_one_right (Real.exp_pos _).le (key n le_rfl)

theorem cos_step_bound {q c s η : ℝ} (hq0 : 0 ≤ q) (hq : q ≤ η ^ 2) (hη : η ≤ 1) (hη0 : 0 ≤ η)
    (hc : |c - (1 - q / 2)| ≤ η * q) (hs : |s| ≤ η * q) (θ : ℝ) :
    |Real.exp (q / 2) * (Real.cos θ * c - Real.sin θ * s) - Real.cos θ| ≤ 5 * η * q := by
  have hq1 : q ≤ η := hq.trans (by nlinarith)
  have he : Real.exp (q / 2) ≤ 2 := by
    have h1 : Real.exp (q / 2) ≤ Real.exp (1 / 2) := Real.exp_le_exp.2 (by linarith)
    have h2 : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
    have h3 : Real.exp 1 < 3 := Real.exp_one_lt_three
    nlinarith [Real.exp_pos (1 / 2)]
  have he0 := Real.exp_pos (q / 2)
  have h4 : |Real.exp (q / 2) * (1 - q / 2) - 1| ≤ η * q := by
    have h5 := Real.add_one_le_exp (q / 2)
    have h6 := Real.add_one_le_exp (-(q / 2))
    have h7 : Real.exp (q / 2) * Real.exp (-(q / 2)) = 1 := by rw [← Real.exp_add]; simp
    rw [abs_le]
    constructor
    · nlinarith
    · nlinarith [mul_nonneg hη0 hq0]
  have e1 : Real.exp (q / 2) * (Real.cos θ * c - Real.sin θ * s) - Real.cos θ =
      Real.cos θ * (Real.exp (q / 2) * (1 - q / 2) - 1) +
      Real.cos θ * (Real.exp (q / 2) * (c - (1 - q / 2))) -
      Real.sin θ * (Real.exp (q / 2) * s) := by ring
  rw [e1]
  have hC := Real.abs_cos_le_one θ
  have hS := Real.abs_sin_le_one θ
  have b1 : |Real.cos θ * (Real.exp (q / 2) * (1 - q / 2) - 1)| ≤ η * q := by
    rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) hC).trans h4
  have hηq : 0 ≤ η * q := mul_nonneg hη0 hq0
  have b2 : |Real.cos θ * (Real.exp (q / 2) * (c - (1 - q / 2)))| ≤ 2 * (η * q) := by
    rw [abs_mul, abs_mul, abs_of_pos he0]
    exact (mul_le_of_le_one_left (by positivity) hC).trans
      (mul_le_mul he hc (abs_nonneg _) (by norm_num))
  have b3 : |Real.sin θ * (Real.exp (q / 2) * s)| ≤ 2 * (η * q) := by
    rw [abs_mul, abs_mul, abs_of_pos he0]
    exact (mul_le_of_le_one_left (by positivity) hS).trans
      (mul_le_mul he hs (abs_nonneg _) (by norm_num))
  refine (abs_sub _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add b1 b2)) b3).trans ?_)
  linarith

/-- The characteristic function of the total gain, after compensation. -/
theorem E0_cos_gains (h : IsLaw ν) (hX : Pred X) (h0 : ∀ j ω, E1 ν (X j ω) = 0) {η : ℝ}
    (hη0 : 0 ≤ η) (hη : η ≤ 1) (h1 : ∀ j ω e, |X j ω e| ≤ η) {Q : ℝ} (hQ : ∀ ω, qv ν X n ω ≤ Q)
    (φ : ℝ) :
    |E0 ν (fun ω => Real.cos (φ + gains X n ω) * Real.exp (qv ν X n ω / 2)) - Real.cos φ| ≤
      5 * η * (Real.exp (Q / 2) * Q) := by
  have hstep : ∀ k < n, |E0 ν (fun ω => Real.cos (φ + gains X (k + 1) ω) *
      Real.exp (qv ν X (k + 1) ω / 2)) -
      E0 ν (fun ω => Real.cos (φ + gains X k ω) * Real.exp (qv ν X k ω / 2))| ≤
      5 * η * Real.exp (Q / 2) * E0 ν (cvar ν X k) := fun k hk => by
    have hp1 := gains_pastDep hX k
    have hp2 := qv_pastDep (ν := ν) hX k
    have hp3 := cvar_pastDep (ν := ν) hX k
    have e1 : ∀ ω, Real.cos (φ + gains X (k + 1) ω) * Real.exp (qv ν X (k + 1) ω / 2) =
        Real.exp (qv ν X k ω / 2) * Real.exp (cvar ν X k ω / 2) * Real.cos (φ + gains X k ω) *
          Real.cos (atk X k ω) + -(Real.exp (qv ν X k ω / 2) * Real.exp (cvar ν X k ω / 2) *
          Real.sin (φ + gains X k ω)) * Real.sin (atk X k ω) := fun ω => by
      have : qv ν X (k + 1) ω / 2 = qv ν X k ω / 2 + cvar ν X k ω / 2 := by
        simp only [qv, Finset.sum_range_succ]; ring
      rw [gains_succ, ← add_assoc, Real.cos_add, this, Real.exp_add]; ring
    rw [E0_congr e1, E0_add,
      E0_step h hX hk (g := fun ω => Real.exp (qv ν X k ω / 2) * Real.exp (cvar ν X k ω / 2) *
        Real.cos (φ + gains X k ω)) (fun ω ω' hs => by
          simp only [hp1 ω ω' hs, hp2 ω ω' hs, hp3 ω ω' hs]) fun x y => x * Real.cos y,
      E0_step h hX hk (g := fun ω => -(Real.exp (qv ν X k ω / 2) * Real.exp (cvar ν X k ω / 2) *
        Real.sin (φ + gains X k ω))) (fun ω ω' hs => by
          simp only [hp1 ω ω' hs, hp2 ω ω' hs, hp3 ω ω' hs]) fun x y => x * Real.sin y,
      ← E0_add, ← E0_sub]
    refine (E0_abs_le h _).trans ?_
    rw [← E0_mul_left]
    refine E0_mono h fun ω => ?_
    rw [E1_mul_left, E1_mul_left]
    set q := cvar ν X k ω with hq
    have hq0 : 0 ≤ q := cvar_nonneg h k ω
    have hq2 : q ≤ η ^ 2 := by
      have := E1_mono h (φ := fun e => X k ω e ^ 2) (ψ := fun _ => η ^ 2) fun e => by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (h1 k ω e) 2
      rwa [E1_const h] at this
    have hx1 : ∀ e, |X k ω e| ≤ 1 := fun e => (h1 k ω e).trans hη
    have hx3 : ∀ e, |X k ω e| ^ 3 ≤ η * X k ω e ^ 2 := fun e => by
      rw [pow_succ, sq_abs, mul_comm]
      exact mul_le_mul_of_nonneg_right (h1 k ω e) (sq_nonneg _)
    have hx4 : ∀ e, |X k ω e| ^ 4 ≤ |X k ω e| ^ 3 := fun e =>
      pow_le_pow_of_le_one (abs_nonneg _) (hx1 e) (by norm_num)
    have hb : E1 ν (fun e => η * X k ω e ^ 2) = η * q := E1_mul_left _ _
    have hc : |E1 ν (fun e => Real.cos (X k ω e)) - (1 - q / 2)| ≤ η * q := by
      have e2 : E1 ν (fun e => Real.cos (X k ω e)) - (1 - q / 2) =
          E1 ν fun e => Real.cos (X k ω e) + (-1 + (1 / 2) * X k ω e ^ 2) := by
        rw [E1_add, E1_add, E1_const h, E1_mul_left]
        change _ = _ + (-1 + 1 / 2 * q); ring
      rw [e2, ← hb]
      refine (E1_abs_le h _).trans (E1_mono h fun e => ?_)
      have := Real.cos_bound (hx1 e)
      have e3 : Real.cos (X k ω e) + (-1 + (1 / 2) * X k ω e ^ 2) =
        Real.cos (X k ω e) - (1 - X k ω e ^ 2 / 2) := by ring
      rw [e3]
      have h5 := pow_nonneg (abs_nonneg (X k ω e)) 3
      linarith [hx3 e, hx4 e]
    have hs : |E1 ν (fun e => Real.sin (X k ω e))| ≤ η * q := by
      have e2 : E1 ν (fun e => Real.sin (X k ω e)) =
          E1 ν fun e => Real.sin (X k ω e) + (-1) * X k ω e := by
        rw [E1_add, E1_mul_left]
        have := h0 k ω
        change _ = _ + -1 * E1 ν (X k ω)
        rw [this]; ring
      rw [e2, ← hb]
      refine (E1_abs_le h _).trans (E1_mono h fun e => ?_)
      have h6 := Real.sin_bound (hx1 e)
      have h5 := pow_nonneg (abs_nonneg (X k ω e)) 3
      have h55 : |X k ω e| ^ 5 ≤ |X k ω e| ^ 3 :=
        pow_le_pow_of_le_one (abs_nonneg _) (hx1 e) (by norm_num)
      have h7 : |X k ω e ^ 3| = |X k ω e| ^ 3 := abs_pow _ _
      have h8 := abs_le.1 h6
      have h9 := abs_le.1 (le_of_eq h7)
      have := hx3 e
      rw [abs_le]
      constructor <;> linarith
    have h10 := cos_step_bound hq0 hq2 hη hη0 hc hs (φ + gains X k ω)
    set u := E1 ν fun e => Real.cos (X k ω e)
    set v := E1 ν fun e => Real.sin (X k ω e)
    have hqk : Real.exp (qv ν X k ω / 2) ≤ Real.exp (Q / 2) := by
      rw [Real.exp_le_exp]
      linarith [(qv_mono (X := X) h hk.le ω).trans (hQ ω)]
    have hE := Real.exp_pos (qv ν X k ω / 2)
    calc _ = Real.exp (qv ν X k ω / 2) * |Real.exp (q / 2) * (Real.cos (φ + gains X k ω) * u -
          Real.sin (φ + gains X k ω) * v) - Real.cos (φ + gains X k ω)| := by
          rw [← abs_of_pos hE, ← abs_mul, abs_of_pos hE]; congr 1; ring
      _ ≤ Real.exp (Q / 2) * (5 * η * q) :=
          mul_le_mul hqk h10 (abs_nonneg _) (Real.exp_pos _).le
      _ = _ := by ring
  have htel : ∀ k ≤ n, |E0 ν (fun ω => Real.cos (φ + gains X k ω) * Real.exp (qv ν X k ω / 2)) -
      Real.cos φ| ≤ 5 * η * Real.exp (Q / 2) * E0 ν (qv ν X k) := by
    intro k
    induction k with
    | zero =>
      intro _
      have : E0 ν (qv ν X 0) = 0 := by
        rw [← E0_const (m := m) (n := n) h 0]; exact E0_congr fun ω => by simp [qv]
      rw [this]
      simp [gains, qv, E0_const h]
    | succ k ih =>
      intro hk
      have e2 : ∀ ω, qv ν X (k + 1) ω = qv ν X k ω + cvar ν X k ω := fun ω =>
        Finset.sum_range_succ _ _
      rw [E0_congr e2, E0_add, mul_add]
      have h1 := ih (Nat.le_of_succ_le hk)
      have h2 := hstep k (Nat.lt_of_succ_le hk)
      refine le_trans ?_ (add_le_add h1 h2)
      refine le_trans (le_of_eq ?_) (abs_add_le _ _)
      congr 1; ring
  refine (htel n le_rfl).trans ?_
  have h2 := E0_mono h hQ
  rw [E0_const h] at h2
  calc _ ≤ 5 * η * Real.exp (Q / 2) * Q := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = _ := by ring

end MartingalePowerUnknownTickSizesSynthesis
