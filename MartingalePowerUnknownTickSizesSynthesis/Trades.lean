/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module


public import MartingalePowerUnknownTickSizesSynthesis.Stakes

/-!
# From predictable stakes to a trading rule

Given small predictable stakes, the trading rule follows them until the capital comes close to `0`
or `1`, and then stops. On the last ticks it stakes as much as it can while the capital stays in
`[0, 1]`. If the largest magnitude has positive probability, then under the reference law the capital
ends at `0` or `1` except on an event whose probability is geometrically small in the number of last
ticks.
-/

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace MartingalePowerUnknownTickSizesSynthesis

open Filter Topology
open scoped BigOperators Classical NNReal

variable {R : Finset ℝ} {m n : ℕ}

/-- The price increment read off one tick. -/
def px (e : Tk R) : ℝ := (e.1 : ℝ) * sgn e.2

/-- The price increment of tick `k`, zero beyond the horizon. -/
def tk (k : ℕ) (ω : Rec R m n) : ℝ := if h : k < n then tick ω ⟨k, h⟩ else 0

/-- The stake at tick `k` with current capital `c`. -/
def stk (thr bst : ℝ) (N : ℕ) (y : ℕ → Rec R m n → ℝ) (k : ℕ) (c : ℝ) (ω : Rec R m n) : ℝ :=
  if k < N then (if thr < c ∧ c < 1 - thr then y k ω else 0) else min c (1 - c) / bst

/-- The capital of the trading rule. -/
def capr (α thr bst : ℝ) (N : ℕ) (y : ℕ → Rec R m n → ℝ) : ℕ → Rec R m n → ℝ
  | 0, _ => α
  | k + 1, ω => capr α thr bst N y k ω + stk thr bst N y k (capr α thr bst N y k ω) ω * tk k ω

/-- Clipping to the unit interval. -/
def clip (x : ℝ) : ℝ := max 0 (min 1 x)

theorem clip_mem (x : ℝ) : 0 ≤ clip x ∧ clip x ≤ 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

theorem clip_of_mem {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : clip x = x := by
  rw [clip, min_eq_right h1, max_eq_right h0]

theorem clip_le (x : ℝ) : clip x ≤ x + max (-x) 0 := by
  unfold clip
  rcases le_total 0 x with h | h
  · rw [max_eq_right (by linarith : -x ≤ 0), max_eq_right (le_min zero_le_one h)]
    linarith [min_le_right 1 x]
  · rw [max_eq_left (by linarith : 0 ≤ -x), max_eq_left ((min_le_right _ _).trans h)]; linarith

theorem le_clip (x : ℝ) : x - max (x - 1) 0 ≤ clip x := by
  unfold clip
  rcases le_total x 1 with h | h
  · rw [min_eq_right h]
    linarith [le_max_right (0 : ℝ) x, le_max_right (x - 1) 0]
  · rw [min_eq_left h, max_eq_right zero_le_one, max_eq_left (by linarith : 0 ≤ x - 1)]; linarith

theorem abs_clip_sub (x y : ℝ) : |clip x - clip y| ≤ |x - y| := by
  unfold clip
  have h1 := abs_max_sub_max_le_max 0 (min 1 x) 0 (min 1 y)
  have h2 := abs_min_sub_min_le_max 1 x 1 y
  rw [sub_self, abs_zero] at h1 h2
  exact h1.trans (max_le (abs_nonneg _) (h2.trans (max_le (abs_nonneg _) le_rfl)))

variable {ν : {r // r ∈ R} → ℝ} {α thr bst : ℝ} {N : ℕ} {y : ℕ → Rec R m n → ℝ}

theorem tk_abs_le (hR : ∀ r ∈ R, 0 < r) (hb : ∀ r ∈ R, r ≤ bst) (k : ℕ) (ω : Rec R m n) :
    |tk k ω| ≤ bst ∨ n ≤ k := by
  by_cases h : k < n
  · left
    rw [tk, dite_eq_left h, tick, abs_mul]
    have h1 := hR _ (ω.2 ⟨k, h⟩).1.2
    have h2 : |sgn (ω.2 ⟨k, h⟩).2| = 1 := by unfold sgn; split_ifs <;> simp
    rw [h2, mul_one, abs_of_pos h1]
    exact hb _ (ω.2 ⟨k, h⟩).1.2
  · right; omega

theorem capr_mem (hR : ∀ r ∈ R, 0 < r) (hb : ∀ r ∈ R, r ≤ bst) (hb0 : 0 < bst)
    (hα : 0 ≤ α ∧ α ≤ 1) (hy : ∀ k ω, |y k ω * tk k ω| ≤ thr) (k : ℕ) (ω : Rec R m n) :
    0 ≤ capr α thr bst N y k ω ∧ capr α thr bst N y k ω ≤ 1 := by
  induction k with
  | zero => exact hα
  | succ k ih =>
    rw [capr]
    set c := capr α thr bst N y k ω
    unfold stk
    split_ifs with h1 h2
    · have := abs_le.1 (hy k ω)
      constructor <;> linarith [h2.1, h2.2]
    · simpa using ih
    · have hm0 : 0 ≤ min c (1 - c) := le_min ih.1 (by linarith [ih.2])
      have h3 : |min c (1 - c) / bst * tk k ω| ≤ min c (1 - c) := by
        rcases tk_abs_le hR hb k ω with h4 | h4
        · rw [abs_mul, abs_div, abs_of_nonneg hm0, abs_of_pos hb0, div_mul_eq_mul_div,
            div_le_iff₀ hb0]
          exact mul_le_mul_of_nonneg_left h4 hm0
        · have : tk k ω = 0 := by simp [tk, not_lt.2 h4]
          rw [this, mul_zero, abs_zero]; exact hm0
      have h5 := abs_le.1 h3
      constructor
      · linarith [min_le_left c (1 - c)]
      · linarith [min_le_right c (1 - c)]

theorem capr_pastDep (hy : ∀ k, PastDep k (y k)) (k : ℕ) : PastDep k (capr α thr bst N y k) := by
  induction k with
  | zero => intro _ _ _; rfl
  | succ k ih =>
    intro ω ω' h
    have h1 := ih ω ω' (h.mono (Nat.le_succ k))
    have h2 := hy k ω ω' (h.mono (Nat.le_succ k))
    have h3 : tk k ω = tk k ω' := by
      unfold tk
      split_ifs with hk
      · rw [tick, tick, h.2 ⟨k, hk⟩ (Nat.lt_succ_self k)]
      · rfl
    rw [capr, capr, h1, h3, stk, stk, h2]

/-- The stakes of the trading rule. -/
def rule (α thr bst : ℝ) (N : ℕ) (y : ℕ → Rec R m n → ℝ) (t : Fin n) (ω : Rec R m n) : ℝ :=
  stk thr bst N y t (capr α thr bst N y t ω) ω

theorem capital_rule (k : ℕ) (ω : Rec R m n) :
    capital α (rule α thr bst N y) k ω = capr α thr bst N y k ω := by
  induction k with
  | zero => simp [capital, capr]
  | succ k ih =>
    rw [capr, ← ih, capital, capital, add_assoc]
    congr 1
    by_cases hk : k < n
    · have h1 : ∀ t : Fin n, (if t.val < k + 1 then rule α thr bst N y t ω * tick ω t else 0) =
          (if t.val < k then rule α thr bst N y t ω * tick ω t else 0) +
          if t = ⟨k, hk⟩ then rule α thr bst N y t ω * tick ω t else 0 := fun t => by
        have h2 : t = ⟨k, hk⟩ ↔ t.val = k := Fin.ext_iff
        by_cases h3 : t.val < k
        · have : t.val < k + 1 := by omega
          have h4 : ¬ t.val = k := by omega
          simp [h2, h3, this, h4]
        · by_cases h4 : t.val = k
          · simp [h2, h4]
          · have : ¬ t.val < k + 1 := by omega
            simp [h2, h3, this, h4]
      simp only [h1, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      congr 1
      have h5 : tk k ω = tick ω ⟨k, hk⟩ := by simp [tk, hk]
      rw [h5, rule]
      change stk thr bst N y k (capr α thr bst N y k ω) ω * _ = _
      rw [← ih]; rfl
    · have h5 : tk k ω = 0 := by simp [tk, hk]
      rw [h5, mul_zero, add_zero]
      refine Finset.sum_congr rfl fun t _ => ?_
      have : t.val < k := lt_of_lt_of_le t.2 (not_lt.1 hk)
      have h6 : t.val < k + 1 := by omega
      simp [this, h6]

theorem rule_adm (hR : ∀ r ∈ R, 0 < r) (hb : ∀ r ∈ R, r ≤ bst) (hb0 : 0 < bst)
    (hα : 0 ≤ α ∧ α ≤ 1) (hyp : ∀ k, PastDep k (y k)) (hy : ∀ k ω, |y k ω * tk k ω| ≤ thr) :
    Adm α (rule α thr bst N y) := by
  refine ⟨fun t ω ω' h => ?_, fun k _ ω => ?_⟩
  · rw [rule, rule, capr_pastDep hyp t ω ω' h, stk, stk, hyp t ω ω' h]
  · rw [capital_rule]; exact (capr_mem hR hb hb0 hα hy k ω).1

theorem payoff_rule (ω : Rec R m n) : tradePayoff α (rule α thr bst N y) ω =
    if 1 ≤ capr α thr bst N y n ω then 1 else 0 := by
  rw [tradePayoff, capital_rule]

/-! ### The following phase -/

/-- The gains of the original stakes. -/
def yX (y : ℕ → Rec R m n → ℝ) (k : ℕ) (ω : Rec R m n) (e : Tk R) : ℝ := y k ω * px e

theorem atk_yX (k : ℕ) (ω : Rec R m n) : atk (yX y) k ω = y k ω * tk k ω := by
  unfold atk tk
  split_ifs <;> simp [yX, px, tick]

theorem E1_px (ν : {r // r ∈ R} → ℝ) : E1 ν (px (R := R)) = 0 :=
  E1_odd fun r => by simp [px, sgn]

/-- Once the rule has stopped its capital stays constant until tick `N`. -/
theorem capr_frozen {k j : ℕ} (hkj : k ≤ j) (hj : j ≤ N) (ω : Rec R m n)
    (h : ¬(thr < capr α thr bst N y k ω ∧ capr α thr bst N y k ω < 1 - thr)) :
    capr α thr bst N y j ω = capr α thr bst N y k ω := by
  induction j, hkj using Nat.le_induction with
  | base => rfl
  | succ j hkj ih =>
    have h1 := ih (Nat.le_of_succ_le hj)
    rw [capr, h1, stk, ite_eq_left (Nat.lt_of_succ_le hj), ite_eq_right h, zero_mul, add_zero]

/-- The gains skipped on the event described by `I`. -/
def skip (I : ℕ → Rec R m n → Prop) (y : ℕ → Rec R m n → ℝ) (N : ℕ) (ω : Rec R m n) : ℝ :=
  ∑ k ∈ Finset.range N, (if I k ω then (1 : ℝ) else 0) * atk (yX y) k ω

theorem E0_skip (h : IsLaw ν) (hyp : ∀ k, PastDep k (y k)) {I : ℕ → Rec R m n → Prop}
    (hI : ∀ k ω ω', SamePast k ω ω' → (I k ω ↔ I k ω')) : E0 ν (skip I y N) = 0 := by
  unfold skip
  rw [E0_sum]
  refine Finset.sum_eq_zero fun k _ => ?_
  refine E0_mul_atk h (fun j e ω ω' hs => ?_) (fun j ω => ?_) k fun ω ω' hs => ?_
  · simp only [yX, hyp j ω ω' hs]
  · change E1 ν (fun e => y j ω * px e) = 0
    rw [E1_mul_left, E1_px, mul_zero]
  · simp only [hI k ω ω' hs]

/-- A bound for the distance between the capital after the following phase and the clipped original
capital, by the threshold, the overshoots of the original capital and the skipped gains. -/
theorem capr_near (hR : ∀ r ∈ R, 0 < r) (hb : ∀ r ∈ R, r ≤ bst) (hb0 : 0 < bst)
    (hα : 0 ≤ α ∧ α ≤ 1) (hthr : 0 ≤ thr ∧ thr < 1 / 2)
    (hy : ∀ k ω, |y k ω * tk k ω| ≤ thr) (ω : Rec R m n) :
    |capr α thr bst N y N ω - clip (α + gains (yX y) N ω)| ≤
      2 * thr + max (-(α + gains (yX y) N ω)) 0 + max (α + gains (yX y) N ω - 1) 0 +
        skip (fun k ω => capr α thr bst N y k ω ≤ thr) y N ω -
        skip (fun k ω => 1 - thr ≤ capr α thr bst N y k ω) y N ω := by
  set c := fun k => capr α thr bst N y k ω with hc
  set C := α + gains (yX y) N ω with hC
  set Lo := skip (fun k ω => capr α thr bst N y k ω ≤ thr) y N ω with hLo
  set Hi := skip (fun k ω => 1 - thr ≤ capr α thr bst N y k ω) y N ω with hHi
  have hcm := capr_mem (N := N) hR hb hb0 hα hy N ω
  have hsum : C = c N + Lo + Hi := by
    have key : ∀ k ≤ N, α + gains (yX y) k ω = c k +
        ∑ j ∈ Finset.range k, (if c j ≤ thr then (1 : ℝ) else 0) * atk (yX y) j ω +
        ∑ j ∈ Finset.range k, (if 1 - thr ≤ c j then (1 : ℝ) else 0) * atk (yX y) j ω := by
      intro k
      induction k with
      | zero => intro _; simp [gains, hc, capr]
      | succ k ih =>
        intro hk
        have h1 := ih (Nat.le_of_succ_le hk)
        rw [gains_succ, ← add_assoc, h1, Finset.sum_range_succ, Finset.sum_range_succ]
        have h2 : c (k + 1) = c k + (if thr < c k ∧ c k < 1 - thr then y k ω else 0) * tk k ω := by
          simp only [hc]
          rw [capr, stk, ite_eq_left (Nat.lt_of_succ_le hk)]
        rw [h2, atk_yX]
        by_cases a1 : c k ≤ thr
        · have a2 : ¬ 1 - thr ≤ c k := by linarith [hthr.2]
          have a3 : ¬ (thr < c k ∧ c k < 1 - thr) := fun h => not_lt.2 a1 h.1
          simp only [a1, a2, a3, ite_true, ite_false]; ring
        · by_cases a2 : 1 - thr ≤ c k
          · have a3 : ¬ (thr < c k ∧ c k < 1 - thr) := fun h => not_lt.2 a2 h.2
            simp only [a1, a2, a3, ite_true, ite_false]; ring
          · have a3 : thr < c k ∧ c k < 1 - thr := ⟨not_le.1 a1, not_le.1 a2⟩
            simp only [a1, a2, a3, ite_true, ite_false, and_self]; ring
    exact key N le_rfl
  have hstop : ∀ k < N, ¬(thr < c k ∧ c k < 1 - thr) → c N = c k := fun k hk h =>
    capr_frozen hk.le le_rfl ω h
  have m1 := le_max_right (-C) 0
  have m2 := le_max_right (C - 1) 0
  by_cases a1 : c N ≤ thr
  · have hHi0 : Hi = 0 := Finset.sum_eq_zero fun k hk => by
      have : ¬ 1 - thr ≤ c k := fun h => by
        have := hstop k (Finset.mem_range.1 hk) fun h' => not_lt.2 h h'.2
        linarith [hthr.2]
      rw [ite_eq_right this, zero_mul]
    have h1 := clip_le C
    have h2 := (clip_mem C).1
    have h3 : |c N - clip C| ≤ c N + clip C := by
      rw [abs_le]; constructor <;> linarith [hcm.1]
    linarith
  · by_cases a2 : 1 - thr ≤ c N
    · have hLo0 : Lo = 0 := Finset.sum_eq_zero fun k hk => by
        have : ¬ c k ≤ thr := fun h => by
          have := hstop k (Finset.mem_range.1 hk) fun h' => not_lt.2 h h'.1
          linarith [hthr.2]
        rw [ite_eq_right this, zero_mul]
      have h1 := le_clip C
      have h2 := (clip_mem C).2
      have h3 : |c N - clip C| ≤ (1 - c N) + (1 - clip C) := by
        rw [abs_le]; constructor <;> linarith [hcm.2]
      linarith
    · have hlive : ∀ k < N, thr < c k ∧ c k < 1 - thr := fun k hk => by
        by_contra h
        have := hstop k hk h
        rw [this] at a1 a2
        exact h ⟨not_le.1 a1, not_le.1 a2⟩
      have hLo0 : Lo = 0 := Finset.sum_eq_zero fun k hk => by
        rw [ite_eq_right (not_le.2 (hlive k (Finset.mem_range.1 hk)).1), zero_mul]
      have hHi0 : Hi = 0 := Finset.sum_eq_zero fun k hk => by
        rw [ite_eq_right (not_le.2 (hlive k (Finset.mem_range.1 hk)).2), zero_mul]
      have h4 : C = c N := by linarith
      have h5 : clip C = c N := by rw [h4]; exact clip_of_mem hcm.1 hcm.2
      rw [h5, sub_self, abs_zero, hLo0, hHi0]
      linarith [hthr.1]

/-! ### The final phase -/

/-- The indicator that the capital is strictly between `0` and `1`. -/
def und (α thr bst : ℝ) (N : ℕ) (y : ℕ → Rec R m n → ℝ) (k : ℕ) (ω : Rec R m n) : ℝ :=
  if 0 < capr α thr bst N y k ω ∧ capr α thr bst N y k ω < 1 then 1 else 0

theorem stk_final {k : ℕ} (hk : N ≤ k) (c : ℝ) (ω : Rec R m n) :
    stk thr bst N y k c ω = min c (1 - c) / bst := by rw [stk, ite_eq_right (not_lt.2 hk)]

theorem und_step (h : IsLaw ν) (hR : ∀ r ∈ R, 0 < r) (hb : ∀ r ∈ R, r ≤ bst) (hbR : bst ∈ R)
    (hα : 0 ≤ α ∧ α ≤ 1) (hyp : ∀ k, PastDep k (y k)) (hy : ∀ k ω, |y k ω * tk k ω| ≤ thr)
    {ℓ : Rec R m n → ℝ} (hℓ0 : ∀ ω, 0 ≤ ℓ ω) (hℓ : PastDep N ℓ) {k : ℕ} (hk : N ≤ k)
    (hkn : k < n) : E0 ν (fun ω => ℓ ω * und α thr bst N y (k + 1) ω) ≤
      (1 - ν ⟨bst, hbR⟩ / 2) * E0 ν fun ω => ℓ ω * und α thr bst N y k ω := by
  have hb0 : 0 < bst := hR _ hbR
  rw [E0_resample h _ ⟨k, hkn⟩, ← E0_mul_left]
  refine E0_mono h fun ω => ?_
  have hc := capr_pastDep (α := α) (thr := thr) (bst := bst) (N := N) hyp k
  have e1 : ∀ e, ℓ (upd ω ⟨k, hkn⟩ e) = ℓ ω := hℓ.upd (t := ⟨k, hkn⟩) hk ω
  have e2 : ∀ e, capr α thr bst N y (k + 1) (upd ω ⟨k, hkn⟩ e) = capr α thr bst N y k ω +
      min (capr α thr bst N y k ω) (1 - capr α thr bst N y k ω) / bst * px e := fun e => by
    rw [capr, stk_final hk, hc.upd (t := ⟨k, hkn⟩) le_rfl]
    have : tk k (upd ω ⟨k, hkn⟩ e) = px e := by simp [tk, hkn, tick, px, upd_same]
    rw [this]
  have hcm := capr_mem (N := N) hR hb hb0 hα hy k ω
  simp only [e1, E1_mul_left]
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (hℓ0 ω)
  simp only [und, e2]
  set c := capr α thr bst N y k ω
  by_cases hu : 0 < c ∧ c < 1
  · rw [ite_eq_left hu, mul_one]
    -- a tick that settles the capital
    obtain ⟨e₀, he₀, hset⟩ : ∃ e₀ : Tk R, e₀.1 = ⟨bst, hbR⟩ ∧
        ¬(0 < c + min c (1 - c) / bst * px e₀ ∧ c + min c (1 - c) / bst * px e₀ < 1) := by
      rcases le_total c (1 - c) with h1 | h1
      · refine ⟨(⟨bst, hbR⟩, false), rfl, fun h2 => ?_⟩
        have : c + min c (1 - c) / bst * px ((⟨bst, hbR⟩, false) : Tk R) = 0 := by
          rw [min_eq_left h1]; simp only [px, sgn, Bool.false_eq_true, ite_false]; field_simp; ring
        rw [this] at h2; exact lt_irrefl _ h2.1
      · refine ⟨(⟨bst, hbR⟩, true), rfl, fun h2 => ?_⟩
        have : c + min c (1 - c) / bst * px ((⟨bst, hbR⟩, true) : Tk R) = 1 := by
          rw [min_eq_right h1]; simp only [px, sgn, ite_true]; field_simp; ring
        rw [this] at h2; exact lt_irrefl _ h2.2
    have h3 : ∀ e : Tk R, (if 0 < c + min c (1 - c) / bst * px e ∧
        c + min c (1 - c) / bst * px e < 1 then (1 : ℝ) else 0) ≤ 1 + (-1) * if e = e₀ then 1 else 0 :=
      fun e => by
        by_cases he : e = e₀
        · rw [he, ite_eq_right hset]; simp
        · rw [ite_eq_right he]; split_ifs <;> norm_num
    refine (E1_mono h h3).trans (le_of_eq ?_)
    rw [E1_add, E1_const h, E1_mul_left]
    have h4 : E1 ν (fun e => if e = e₀ then (1 : ℝ) else 0) = ν ⟨bst, hbR⟩ * (1 / 2) := by
      simp [E1, he₀]
    rw [h4]; ring
  · have hmin : min c (1 - c) = 0 := by
      rcases not_and_or.1 hu with h1 | h1
      · have : c = 0 := le_antisymm (not_lt.1 h1) hcm.1
        rw [this]; simp
      · have : c = 1 := le_antisymm hcm.2 (not_lt.1 h1)
        rw [this]; simp
    simp only [hmin, zero_div, zero_mul, add_zero, ite_eq_right hu, mul_zero, E1_const h, le_refl]

theorem final_phase (h : IsLaw ν) (hR : ∀ r ∈ R, 0 < r) (hb : ∀ r ∈ R, r ≤ bst) (hbR : bst ∈ R)
    (hα : 0 ≤ α ∧ α ≤ 1) (hyp : ∀ k, PastDep k (y k)) (hy : ∀ k ω, |y k ω * tk k ω| ≤ thr)
    {ℓ : Rec R m n → ℝ} (hℓ0 : ∀ ω, 0 ≤ ℓ ω) (hℓ : PastDep N ℓ) (hN : N ≤ n) :
    E0 ν (fun ω => ℓ ω * capr α thr bst N y N ω) - (1 - ν ⟨bst, hbR⟩ / 2) ^ (n - N) * E0 ν ℓ ≤
      E0 ν fun ω => ℓ ω * tradePayoff α (rule α thr bst N y) ω := by
  have hb0 : 0 < bst := hR _ hbR
  have hν1 : ν ⟨bst, hbR⟩ ≤ 1 := by
    rw [← h.2]; exact Finset.single_le_sum (fun r _ => h.1 r) (Finset.mem_univ _)
  have h1 : ∀ k, N ≤ k → k ≤ n → E0 ν (fun ω => ℓ ω * capr α thr bst N y k ω) =
      E0 ν (fun ω => ℓ ω * capr α thr bst N y N ω) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => intro _; rfl
    | succ k hk ih =>
      intro hkn
      rw [← ih (Nat.le_of_succ_le hkn)]
      have hc := capr_pastDep (α := α) (thr := thr) (bst := bst) (N := N) hyp k
      have e1 : ∀ ω, ℓ ω * capr α thr bst N y (k + 1) ω = ℓ ω * capr α thr bst N y k ω +
          (ℓ ω * stk thr bst N y k (capr α thr bst N y k ω) ω) * px (ω.2 ⟨k, Nat.lt_of_succ_le hkn⟩) :=
        fun ω => by
          have : tk k ω = px (ω.2 ⟨k, Nat.lt_of_succ_le hkn⟩) := by
            simp [tk, Nat.lt_of_succ_le hkn, tick, px]
          rw [capr, this]; ring
      rw [E0_congr e1, E0_add, E0_cond h _ (fun ω ω' hs => by
        rw [hℓ.mono hk ω ω' hs, hc ω ω' hs, stk_final hk, stk_final hk]), E1_px, mul_zero, add_zero]
  have h2 : ∀ k, N ≤ k → k ≤ n → E0 ν (fun ω => ℓ ω * und α thr bst N y k ω) ≤
      (1 - ν ⟨bst, hbR⟩ / 2) ^ (k - N) * E0 ν ℓ := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base =>
      intro _
      rw [Nat.sub_self, pow_zero, one_mul]
      refine E0_mono h fun ω => mul_le_of_le_one_right (hℓ0 ω) ?_
      unfold und; split_ifs <;> norm_num
    | succ k hk ih =>
      intro hkn
      refine (und_step h hR hb hbR hα hyp hy hℓ0 hℓ hk (Nat.lt_of_succ_le hkn)).trans ?_
      rw [Nat.succ_sub hk, pow_succ', mul_assoc]
      exact mul_le_mul_of_nonneg_left (ih (Nat.le_of_succ_le hkn)) (by linarith)
  have h3 : ∀ ω, ℓ ω * capr α thr bst N y n ω ≤
      ℓ ω * tradePayoff α (rule α thr bst N y) ω + ℓ ω * und α thr bst N y n ω := fun ω => by
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (hℓ0 ω)
    rw [payoff_rule, und]
    have hcm := capr_mem (N := N) hR hb hb0 hα hy n ω
    by_cases a1 : 1 ≤ capr α thr bst N y n ω
    · rw [ite_eq_left a1]
      have : (0 : ℝ) ≤ if 0 < capr α thr bst N y n ω ∧ capr α thr bst N y n ω < 1 then 1 else 0 := by
        split_ifs <;> norm_num
      linarith [hcm.2]
    · rw [ite_eq_right a1, zero_add]
      by_cases a2 : 0 < capr α thr bst N y n ω
      · rw [ite_eq_left ⟨a2, not_le.1 a1⟩]; exact hcm.2
      · rw [ite_eq_right fun h => a2 h.1]; exact not_lt.1 a2
  have h4 := E0_mono h h3
  rw [E0_add, h1 n hN le_rfl] at h4
  linarith [h2 n hN le_rfl]

/-- **The finite estimate for a trading rule.** The mean of the payoff against a nonnegative weight
is at least the mean of the clipped original capital, up to explicit errors. -/
theorem rule_lower (h : IsLaw ν) (hR : ∀ r ∈ R, 0 < r) (hb : ∀ r ∈ R, r ≤ bst) (hbR : bst ∈ R)
    (hα : 0 ≤ α ∧ α ≤ 1) (hthr : 0 ≤ thr ∧ thr < 1 / 2) (hyp : ∀ k, PastDep k (y k))
    (hy : ∀ k ω, |y k ω * tk k ω| ≤ thr) (hy0 : ∀ k ω, N ≤ k → y k ω = 0) (hN : N ≤ n)
    {ℓ : Rec R m n → ℝ} (hℓ0 : ∀ ω, 0 ≤ ℓ ω) (hℓ : PastDep N ℓ) :
    E0 ν (fun ω => ℓ ω * clip (α + gains (yX y) n ω)) -
      √(E0 ν fun ω => ℓ ω ^ 2) * √(2 * thr + E0 ν (fun ω => max (-(α + gains (yX y) n ω)) 0) +
        E0 ν fun ω => max (α + gains (yX y) n ω - 1) 0) -
      (1 - ν ⟨bst, hbR⟩ / 2) ^ (n - N) * E0 ν ℓ ≤
      E0 ν fun ω => ℓ ω * tradePayoff α (rule α thr bst N y) ω := by
  have hb0 : 0 < bst := hR _ hbR
  have hgn : ∀ ω, gains (yX y) n ω = gains (yX y) N ω := fun ω => by
    unfold gains
    refine (Finset.sum_subset (Finset.range_mono hN) fun k _ hk => ?_).symm
    rw [atk_yX, hy0 k ω (not_lt.1 fun h => hk (Finset.mem_range.2 h)), zero_mul]
  simp only [hgn]
  refine le_trans ?_ (final_phase h hR hb hbR hα hyp hy hℓ0 hℓ hN)
  refine sub_le_sub_right ?_ _
  set d : Rec R m n → ℝ := fun ω => |capr α thr bst N y N ω - clip (α + gains (yX y) N ω)| with hd
  have hc := fun k => capr_pastDep (α := α) (thr := thr) (bst := bst) (N := N) hyp k
  have h1 : E0 ν d ≤ 2 * thr + E0 ν (fun ω => max (-(α + gains (yX y) N ω)) 0) +
      E0 ν fun ω => max (α + gains (yX y) N ω - 1) 0 := by
    refine (E0_mono h fun ω => capr_near hR hb hb0 hα hthr hy ω).trans (le_of_eq ?_)
    rw [E0_sub, E0_add, E0_add, E0_add, E0_const h,
      E0_skip h hyp fun k ω ω' hs => by rw [hc k ω ω' hs],
      E0_skip h hyp fun k ω ω' hs => by rw [hc k ω ω' hs]]
    ring
  have h2 : E0 ν (fun ω => d ω ^ 2) ≤ E0 ν d := E0_mono h fun ω => by
    have h3 : 0 ≤ d ω := abs_nonneg _
    have h4 : d ω ≤ 1 := by
      have a1 := capr_mem (N := N) hR hb hb0 hα hy N ω
      have a2 := clip_mem (α + gains (yX y) N ω)
      simp only [hd]; rw [abs_le]; constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]
    nlinarith
  have h5 := (E0_mul_le h ℓ d).trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (h2.trans h1))
    (Real.sqrt_nonneg _))
  have h6 : E0 ν (fun ω => ℓ ω * clip (α + gains (yX y) N ω)) ≤
      E0 ν (fun ω => ℓ ω * capr α thr bst N y N ω) + E0 ν fun ω => ℓ ω * d ω := by
    rw [← E0_add]
    refine E0_mono h fun ω => ?_
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (hℓ0 ω)
    have := neg_abs_le (capr α thr bst N y N ω - clip (α + gains (yX y) N ω))
    simp only [hd]; linarith
  linarith

end MartingalePowerUnknownTickSizesSynthesis
