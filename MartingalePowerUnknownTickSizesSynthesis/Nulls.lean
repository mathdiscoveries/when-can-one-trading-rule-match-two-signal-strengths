/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module


public import MartingalePowerUnknownTickSizesSynthesis.Trades

/-!
# From predictable stakes to a null law

Start at a constant `q > 0` and add predictable stakes on a score that has mean zero and is
uncorrelated with the price. Let each gain be at most the threshold `thr` in absolute value, and
stop once the sum is at most `thr`. The stopped sum divided by `q` is a null density. This bounds
the mean of every randomized decision.
-/

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace MartingalePowerUnknownTickSizesSynthesis

open Filter Topology
open scoped BigOperators Classical NNReal

variable {R : Finset ℝ} {m n : ℕ}

/-- The gains of the stakes `y` on the score `a`. -/
def aX (a : Tk R → ℝ) (y : ℕ → Rec R m n → ℝ) (k : ℕ) (ω : Rec R m n) (e : Tk R) : ℝ := y k ω * a e

/-- The stopped density. -/
def dens (q thr : ℝ) (a : Tk R → ℝ) (y : ℕ → Rec R m n → ℝ) : ℕ → Rec R m n → ℝ
  | 0, _ => q
  | k + 1, ω => dens q thr a y k ω + if thr < dens q thr a y k ω then atk (aX a y) k ω else 0

variable {ν : {r // r ∈ R} → ℝ} {q thr : ℝ} {a : Tk R → ℝ} {y : ℕ → Rec R m n → ℝ}

theorem aX_pred (hyp : ∀ k, PastDep k (y k)) : Pred (aX a y) := fun j e ω ω' hs => by
  simp only [aX, hyp j ω ω' hs]

theorem aX_mean (ha : E1 ν a = 0) (j : ℕ) (ω : Rec R m n) : E1 ν (aX a y j ω) = 0 := by
  change E1 ν (fun e => y j ω * a e) = 0
  rw [E1_mul_left, ha, mul_zero]

theorem dens_pastDep (hyp : ∀ k, PastDep k (y k)) (k : ℕ) : PastDep k (dens q thr a y k) := by
  induction k with
  | zero => intro _ _ _; rfl
  | succ k ih =>
    intro ω ω' hs
    rw [dens, dens, ih ω ω' (hs.mono (Nat.le_succ k)), atk_pastDep (aX_pred hyp) k ω ω' hs]

theorem dens_nonneg (hq : 0 ≤ q) (hy : ∀ k ω, |atk (aX a y) k ω| ≤ thr) (k : ℕ) (ω : Rec R m n) :
    0 ≤ dens q thr a y k ω := by
  induction k with
  | zero => exact hq
  | succ k ih =>
    rw [dens]
    split_ifs with h
    · linarith [(abs_le.1 (hy k ω)).1]
    · simpa using ih

theorem dens_eq (k : ℕ) (ω : Rec R m n) : dens q thr a y k ω =
    q + ∑ j ∈ Finset.range k, (if thr < dens q thr a y j ω then (1 : ℝ) else 0) * atk (aX a y) j ω := by
  induction k with
  | zero => simp [dens]
  | succ k ih =>
    rw [dens, Finset.sum_range_succ, ← add_assoc, ← ih]
    split_ifs <;> simp

theorem E0_dens (h : IsLaw ν) (ha : E1 ν a = 0) (hyp : ∀ k, PastDep k (y k)) (k : ℕ) :
    E0 ν (dens q thr a y k) = q := by
  rw [E0_congr (dens_eq k), E0_add, E0_const h, E0_sum, Finset.sum_eq_zero, add_zero]
  intro j _
  refine E0_mul_atk h (aX_pred hyp) (aX_mean ha) j fun ω ω' hs => ?_
  rw [dens_pastDep hyp j ω ω' hs]

/-- The stopped density is orthogonal to every stake on the price. -/
theorem E0_dens_tick (h : IsLaw ν) (ha : E1 ν a = 0) (hax : E1 ν (fun e => a e * px e) = 0)
    (hyp : ∀ k, PastDep k (y k)) (t : Fin n) {g : Rec R m n → ℝ} (hg : PastDep t.val g) :
    E0 ν (fun ω => g ω * dens q thr a y n ω * tick ω t) = 0 := by
  have htick : ∀ ω : Rec R m n, tick ω t = px (ω.2 t) := fun ω => rfl
  have key : ∀ k, t.val ≤ k → E0 ν (fun ω => g ω * dens q thr a y k ω * tick ω t) = 0 := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base =>
      simp only [htick]
      rw [E0_cond h t (g := fun ω => g ω * dens q thr a y t.val ω) (fun ω ω' hs => by
        simp only [hg ω ω' hs, dens_pastDep hyp _ ω ω' hs]), E1_px, mul_zero]
    | succ k hk ih =>
      have e1 : ∀ ω, g ω * dens q thr a y (k + 1) ω * tick ω t =
          g ω * dens q thr a y k ω * tick ω t +
          (g ω * tick ω t * if thr < dens q thr a y k ω then (1 : ℝ) else 0) * atk (aX a y) k ω :=
        fun ω => by rw [dens]; split_ifs <;> ring
      rw [E0_congr e1, E0_add, ih, zero_add]
      rcases hk.eq_or_lt with h1 | h1
      · have e2 : ∀ ω, (g ω * tick ω t * if thr < dens q thr a y k ω then (1 : ℝ) else 0) *
            atk (aX a y) k ω = (g ω * (if thr < dens q thr a y k ω then (1 : ℝ) else 0) * y k ω) *
              (fun e => a e * px e) (ω.2 t) := fun ω => by
          have : atk (aX a y) k ω = y k ω * a (ω.2 t) := by
            subst h1; simp [atk, aX]
          rw [this, htick]; ring
        rw [E0_congr e2, E0_cond h t (φ := fun e => a e * px e), hax, mul_zero]
        intro ω ω' hs
        simp only [hg ω ω' hs, dens_pastDep hyp k ω ω' (h1 ▸ hs), hyp k ω ω' (h1 ▸ hs)]
      · refine E0_mul_atk h (aX_pred hyp) (aX_mean ha) k fun ω ω' hs => ?_
        rw [hg ω ω' (hs.mono h1.le), dens_pastDep hyp k ω ω' hs, htick, htick, hs.2 t h1]
  exact key n t.2.le

/-- Every randomized decision has mean at most `q α` against the stopped density. -/
theorem rand_dens_le (h : IsLaw ν) (ha : E1 ν a = 0) (hax : E1 ν (fun e => a e * px e) = 0)
    (hyp : ∀ k, PastDep k (y k)) (hq : 0 < q) (hy : ∀ k ω, |atk (aX a y) k ω| ≤ thr) {α : ℝ}
    {f : Rec R m n → ℝ} (hf : f ∈ randPayoffs R m n α) :
    E0 ν (fun ω => dens q thr a y n ω * f ω) ≤ q * α := by
  have h1 := hf.2 _ (isNull_of_density h (N := fun ω => dens q thr a y n ω / q)
    (fun ω => div_nonneg (dens_nonneg hq.le hy n ω) hq.le)
    (by
      have : E0 ν (fun ω => dens q thr a y n ω / q) = E0 ν (fun ω => dens q thr a y n ω * q⁻¹) :=
        E0_congr fun ω => div_eq_mul_inv _ _
      rw [this, E0_mul_right, E0_dens h ha hyp n, mul_inv_cancel₀ hq.ne'])
    (fun t g hg => by
      have : ∀ ω, g ω * (dens q thr a y n ω / q) * tick ω t =
          (g ω * dens q thr a y n ω * tick ω t) * q⁻¹ := fun ω => by rw [div_eq_mul_inv]; ring
      rw [E0_congr this, E0_mul_right, E0_dens_tick h ha hax hyp t hg, zero_mul]))
  have h2 : ∑ ω, p0 ν ω * (dens q thr a y n ω / q) * f ω =
      E0 ν (fun ω => dens q thr a y n ω * f ω) * q⁻¹ := by
    rw [← E0_mul_right]
    exact Finset.sum_congr rfl fun ω _ => by rw [div_eq_mul_inv]; ring
  rw [h2, ← div_eq_mul_inv, div_le_iff₀ hq] at h1
  linarith

/-- **The finite estimate for randomized decisions.** -/
theorem rand_upper (h : IsLaw ν) (ha : E1 ν a = 0) (hax : E1 ν (fun e => a e * px e) = 0)
    (hyp : ∀ k, PastDep k (y k)) (hq : 0 < q) (hthr : 0 ≤ thr)
    (hy : ∀ k ω, |atk (aX a y) k ω| ≤ thr) {α : ℝ}
    {f ℓ : Rec R m n → ℝ} (hf : f ∈ randPayoffs R m n α) (hℓ : ∀ ω, 0 ≤ ℓ ω) :
    E0 ν (fun ω => ℓ ω * f ω) ≤
      q * α + thr + E0 ν fun ω => max (ℓ ω - (q + gains (aX a y) n ω)) 0 := by
  have h1 := rand_dens_le h ha hax hyp hq hy hf
  have hpt : ∀ ω, ℓ ω * f ω ≤ dens q thr a y n ω * f ω + (max (ℓ ω - (q + gains (aX a y) n ω)) 0 +
      (thr + (q + gains (aX a y) n ω - dens q thr a y n ω))) := fun ω => by
    have hf1 := hf.1 ω
    set N := dens q thr a y n ω with hN
    set C := q + gains (aX a y) n ω with hC
    have hN0 : 0 ≤ N := dens_nonneg hq.le hy n ω
    have h2 : max (ℓ ω - N) 0 ≤ max (ℓ ω - C) 0 + (thr + (C - N)) := by
      by_cases hs : N ≤ thr
      · have a1 := le_max_left (ℓ ω - C) 0
        refine max_le (by linarith) ?_
        linarith [hℓ ω]
      · -- never stopped
        have hlive : ∀ k ≤ n, thr < dens q thr a y k ω := by
          intro k hk
          by_contra hk'
          have hfro : ∀ j, k ≤ j → dens q thr a y j ω = dens q thr a y k ω := by
            intro j hj
            induction j, hj using Nat.le_induction with
            | base => rfl
            | succ j _ ih => rw [dens, ih, ite_eq_right hk', add_zero]
          exact hs (by rw [hN, hfro n hk]; exact not_lt.1 hk')
        have : C = N := by
          rw [hN, dens_eq, hC, gains]
          congr 1
          refine Finset.sum_congr rfl fun j hj => ?_
          rw [ite_eq_left (hlive j (Finset.mem_range.1 hj).le), one_mul]
        rw [this]; linarith
    have h3 : (ℓ ω - N) * f ω ≤ max (ℓ ω - N) 0 := by
      calc _ ≤ max (ℓ ω - N) 0 * f ω := mul_le_mul_of_nonneg_right (le_max_left _ _) hf1.1
        _ ≤ _ := mul_le_of_le_one_right (le_max_right _ _) hf1.2
    linarith
  refine (E0_mono h hpt).trans ?_
  rw [E0_add, E0_add, E0_add, E0_const h, E0_sub, E0_add, E0_const h,
    E0_gains h (aX_pred hyp) (aX_mean ha) n, E0_dens h ha hyp n]
  linarith

end MartingalePowerUnknownTickSizesSynthesis
