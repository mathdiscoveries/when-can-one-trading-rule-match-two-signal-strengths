/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module


public import MartingalePowerUnknownTickSizesSynthesis.CountLLN
public import MartingalePowerUnknownTickSizesSynthesis.Down

/-!
# The grid for growing memory
-/

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace MartingalePowerUnknownTickSizesSynthesis

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators Classical NNReal

variable {R : Finset ℝ} {m n : ℕ} {ν : {r // r ∈ R} → ℝ}

/-- The number of ticks set aside at each end. -/
def kk (n : ℕ) : ℕ := Nat.sqrt (Nat.sqrt n) / 2

theorem kk_four (n : ℕ) : kk n ^ 4 ≤ n := by
  have h1 : kk n ≤ Nat.sqrt (Nat.sqrt n) := Nat.div_le_self _ _
  calc kk n ^ 4 ≤ Nat.sqrt (Nat.sqrt n) ^ 4 := Nat.pow_le_pow_left h1 4
    _ = (Nat.sqrt (Nat.sqrt n) ^ 2) ^ 2 := by ring
    _ ≤ Nat.sqrt n ^ 2 := Nat.pow_le_pow_left (Nat.sqrt_le' _) 2
    _ ≤ n := Nat.sqrt_le' _

theorem kk_two (n : ℕ) : kk n + kk n ≤ n := by
  have h1 : Nat.sqrt (Nat.sqrt n) ≤ n := (Nat.sqrt_le_self _).trans (Nat.sqrt_le_self _)
  unfold kk; omega

theorem kk_top : Tendsto kk atTop atTop := by
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [eventually_ge_atTop ((2 * b) ^ 2 * (2 * b) ^ 2)] with n hn
  have h1 : (2 * b) ^ 2 ≤ Nat.sqrt n := Nat.le_sqrt.2 hn
  have h2 : 2 * b ≤ Nat.sqrt (Nat.sqrt n) := Nat.le_sqrt'.2 h1
  unfold kk; omega

theorem kk_sq (n : ℕ) : (kk n : ℝ) ^ 2 / n ≤ 1 / √n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : ((kk n : ℝ) ^ 2) ≤ √n := Real.le_sqrt_of_sq_le (by
    have := kk_four n
    rw [← pow_mul]; exact_mod_cast this)
  rw [div_le_div_iff₀ hn0 (Real.sqrt_pos.2 hn0)]
  calc (kk n : ℝ) ^ 2 * √n ≤ √n * √n := by gcongr
    _ = 1 * n := by rw [Real.mul_self_sqrt hn0.le, one_mul]

theorem kk_lim : Tendsto (fun n : ℕ => (kk n : ℝ) / n) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ => 1 / √(n : ℝ)) atTop (𝓝 0) := by
    simp only [one_div]
    exact tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  refine squeeze_zero (fun n => by positivity) (fun n => (?_ : _ ≤ _).trans (kk_sq n)) h1
  gcongr
  have : kk n ≤ kk n ^ 2 := Nat.le_self_pow (by norm_num) _
  exact_mod_cast this

/-- An upper bound for the absolute value of the growing-memory weight. -/
def gδ (H : ℝ) : ℝ := √√(1 / √H)

/-- The ticks on which the growing-memory weight is used. -/
def keep (m n : ℕ) (t : ℕ) (x : ℕ → Bool) : Prop :=
  kk n ≤ t ∧ t < n - kk n ∧ |mU m t x| ≤ gδ (pairs m n) * √(pairs m n) ∧
    mQ m (t + 1) x ≤ 2 * pairs m n

/-- The growing-memory weight. -/
def gw (m n : ℕ) (t : ℕ) (x : ℕ → Bool) : ℝ :=
  if keep m n t x then mU m t x / √(pairs m n) else 0

theorem keep_dep (m n t : ℕ) (x y : ℕ → Bool) (h : ∀ q < m + t, x q = y q) :
    keep m n t x ↔ keep m n t y := by
  have h1 : mU m t x = mU m t y := mU_dep (p := m + t) (by omega) x y h
  have h2 : mQ m (t + 1) x = mQ m (t + 1) y := Finset.sum_congr rfl fun s hs => by
    have := Finset.mem_range.1 hs
    have q : mU m s x = mU m s y := mU_dep (p := m + t) (by omega) x y h
    rw [q]
  simp only [keep, h1, h2]

theorem gw_dep (m n t : ℕ) : DepBelow (m + t) (gw m n t) := fun x y h => by
  have h1 : mU m t x = mU m t y := mU_dep (p := m + t) (by omega) x y h
  simp only [gw, keep_dep m n t x y h, h1]

theorem gδ_nonneg (H : ℝ) : 0 ≤ gδ H := Real.sqrt_nonneg _

theorem gw_bound (m n t : ℕ) (x : ℕ → Bool) : |gw m n t x| ≤ gδ (pairs m n) := by
  unfold gw
  split_ifs with h
  · rw [abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact div_le_of_le_mul₀ (Real.sqrt_nonneg _) (gδ_nonneg _) h.2.2.1
  · rw [abs_zero]; exact gδ_nonneg _

theorem mQ_mono (m : ℕ) (x : ℕ → Bool) : Monotone fun N => mQ m N x := fun a b hab =>
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hab) fun _ _ _ => sq_nonneg _

theorem mQ_nonneg (m N : ℕ) (x : ℕ → Bool) : 0 ≤ mQ m N x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem gw_energy (m n : ℕ) (x : ℕ → Bool) (N : ℕ) :
    ∑ t ∈ Finset.range N, gw m n t x ^ 2 ≤ 2 := by
  rcases le_or_gt (pairs m n) 0 with hH | hH
  · have : ∀ t, gw m n t x = 0 := fun t => by
      unfold gw; rw [Real.sqrt_eq_zero_of_nonpos hH, div_zero]; split_ifs <;> rfl
    simp [this]
  -- the running total of the used squares never passes `2 h`
  have key : ∀ N, ∑ t ∈ Finset.range N, (if keep m n t x then mU m t x ^ 2 else 0) ≤ 2 * pairs m n := by
    intro N
    induction N with
    | zero => simp [hH.le]
    | succ N ih =>
      rw [Finset.sum_range_succ]
      by_cases hk : keep m n N x
      · rw [ite_eq_left hk]
        refine le_trans ?_ hk.2.2.2
        rw [mQ, Finset.sum_range_succ]
        gcongr with t _
        split_ifs
        exacts [le_rfl, sq_nonneg _]
      · rw [ite_eq_right hk, add_zero]; exact ih
  have e : ∀ t, gw m n t x ^ 2 = (if keep m n t x then mU m t x ^ 2 else 0) / pairs m n :=
    fun t => by
      unfold gw
      split_ifs
      · rw [div_pow, Real.sq_sqrt hH.le]
      · simp
  rw [Finset.sum_congr rfl fun t _ => e t, ← Finset.sum_div, div_le_iff₀ hH]
  exact key N

/-- The squared counts on the ticks that are not used. -/
def drp (m n : ℕ) (x : ℕ → Bool) : ℝ :=
  ∑ t ∈ Finset.range n, if keep m n t x then 0 else mU m t x ^ 2

theorem drp_nonneg (m n : ℕ) (x : ℕ → Bool) : 0 ≤ drp m n x :=
  Finset.sum_nonneg fun _ _ => by split_ifs; exacts [le_rfl, sq_nonneg _]

theorem drp_le (hH : 0 < pairs m n) (x : ℕ → Bool) : drp m n x ≤
    ∑ t ∈ Finset.range (kk n), mU m t x ^ 2 + ∑ t ∈ Finset.Ico (n - kk n) n, mU m t x ^ 2 +
      (∑ t ∈ Finset.range n, mU m t x ^ 4) / (gδ (pairs m n) ^ 2 * pairs m n) +
        2 * |mQ m n x - pairs m n| := by
  set H := pairs m n with hHd
  have hδ : 0 < gδ H := by unfold gδ; positivity
  have hkn := kk_two n
  have e1 : ∑ t ∈ Finset.range (kk n), mU m t x ^ 2 =
      ∑ t ∈ Finset.range n, if t < kk n then mU m t x ^ 2 else 0 := by
    rw [← Finset.sum_filter]
    congr 1; ext t; simp; omega
  have e2 : ∑ t ∈ Finset.Ico (n - kk n) n, mU m t x ^ 2 =
      ∑ t ∈ Finset.range n, if n - kk n ≤ t then mU m t x ^ 2 else 0 := by
    rw [← Finset.sum_filter]
    congr 1; ext t; simp [and_comm]
  have e3 : ∑ t ∈ Finset.range n, (if 2 * H < mQ m n x then mU m t x ^ 2 else 0) ≤
      2 * |mQ m n x - H| := by
    split_ifs with hQ
    · change mQ m n x ≤ _
      have := le_abs_self (mQ m n x - H)
      linarith
    · simp
  refine le_trans ?_ (add_le_add_right e3 _)
  rw [e1, e2, Finset.sum_div, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun t ht => ?_
  have ht' := Finset.mem_range.1 ht
  have p1 : 0 ≤ mU m t x ^ 2 := sq_nonneg _
  have p2 : 0 ≤ mU m t x ^ 4 / (gδ H ^ 2 * H) := by positivity
  have n1 : 0 ≤ if t < kk n then mU m t x ^ 2 else 0 := by split_ifs <;> first | exact p1 | exact le_rfl
  have n2 : 0 ≤ if n - kk n ≤ t then mU m t x ^ 2 else 0 := by
    split_ifs <;> first | exact p1 | exact le_rfl
  have n3 : 0 ≤ if 2 * H < mQ m n x then mU m t x ^ 2 else 0 := by
    split_ifs <;> first | exact p1 | exact le_rfl
  by_cases hk : keep m n t x
  · rw [ite_eq_left hk]; linarith
  rw [ite_eq_right hk]
  by_cases h1 : t < kk n
  · rw [ite_eq_left h1]; linarith
  by_cases h2 : n - kk n ≤ t
  · rw [ite_eq_left h2]; linarith
  by_cases h3 : 2 * H < mQ m n x
  · rw [ite_eq_left h3]; linarith
  have h4 : ¬|mU m t x| ≤ gδ H * √H := fun h4 => hk ⟨by omega, by omega, h4,
    (mQ_mono m x (show t + 1 ≤ n by omega)).trans (not_lt.1 h3)⟩
  have h5 : gδ H ^ 2 * H ≤ mU m t x ^ 2 := by
    rw [← sq_abs (mU m t x)]
    calc gδ H ^ 2 * H = (gδ H * √H) ^ 2 := by rw [mul_pow, Real.sq_sqrt hH.le]
      _ ≤ _ := pow_le_pow_left₀ (by positivity) (not_le.1 h4).le 2
  have h6 : mU m t x ^ 2 ≤ mU m t x ^ 4 / (gδ H ^ 2 * H) := by
    rw [le_div_iff₀ (by positivity)]
    calc mU m t x ^ 2 * (gδ H ^ 2 * H) ≤ mU m t x ^ 2 * mU m t x ^ 2 := by gcongr
      _ = _ := by ring
  linarith

variable {ms ns : ℕ → ℕ}

/-- The dropped part is negligible. -/
theorem drp_small (h : Reg ms ns) : ∃ w : ℕ → ℝ, Tendsto w atTop (𝓝 0) ∧ ∀ᶠ i in atTop,
    ∀ {R : Finset ℝ} {ν : {r // r ∈ R} → ℝ}, IsLaw ν →
      E0 ν (fun ω : Rec R (ms i) (ns i) => drp (ms i) (ns i) (sig ω)) ≤
        w i * pairs (ms i) (ns i) := by
  set r1 : ℕ → ℝ := fun i => (ms i : ℝ) ^ 4 / ns i with hr1
  set r2 : ℕ → ℝ := fun i => √((1 / 2) ^ ms i) with hr2
  set r3 : ℕ → ℝ := fun i => 1 / √(pairs (ms i) (ns i)) with hr3
  have l1 : Tendsto r1 atTop (𝓝 0) := h.m_lim
  have l2 : Tendsto r2 atTop (𝓝 0) := h.d_lim
  have l3 : Tendsto r3 atTop (𝓝 0) := h.h_lim
  have l4 : Tendsto (fun i => (kk (ns i) : ℝ) / ns i) atTop (𝓝 0) := kk_lim.comp h.n_top
  refine ⟨fun i => 16 * ((kk (ns i) : ℝ) / ns i) * (1 + r1 i) +
    ((128 + 32 * r1 i) * r3 i + 2560 * (1 + r1 i) * r2 i) * √(r3 i) +
    2 * lnE (r1 i) (r2 i) (r3 i), ?_, ?_⟩
  · have a1 := (l4.const_mul 16).mul (l1.const_add 1)
    have a2 := (((l1.const_mul 32).const_add 128).mul l3).add
      (((l1.const_add 1).const_mul 2560).mul l2)
    have a3 := a2.mul l3.sqrt
    have a4 := (a1.add a3).add (h.lnE_lim.const_mul 2)
    convert a4 using 2
    simp
  filter_upwards [h.ev] with i hi R ν hν
  obtain ⟨hm, hn⟩ := hi
  set m := ms i
  set n := ns i
  have hH : 0 < pairs m n := pairs_pos hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  refine (E0_mono hν fun ω => drp_le hH (sig ω)).trans ?_
  simp only [div_eq_mul_inv _ (gδ (pairs m n) ^ 2 * pairs m n)]
  rw [E0_add, E0_add, E0_add, E0_mul_left, E0_mul_right, E0_sum, E0_sum, E0_sum]
  have hβ : (kk n : ℝ) * bβ m n ≤ 8 * ((kk n : ℝ) / n) * (1 + r1 i) * pairs m n := by
    have := nβ_le hm hn
    calc (kk n : ℝ) * bβ m n = (kk n : ℝ) / n * (n * bβ m n) := by field_simp
      _ ≤ (kk n : ℝ) / n * (8 * pairs m n * (1 + m ^ 4 / n)) := by gcongr
      _ = _ := by simp only [hr1]; ring
  have b1 : ∑ t ∈ Finset.range (kk n), E0 ν (fun ω : Rec R m n => mU m t (sig ω) ^ 2) ≤
      kk n * bβ m n := by
    refine (Finset.sum_le_sum fun t ht => E0_mU_sq hν ?_).trans (le_of_eq (by simp))
    have := Finset.mem_range.1 ht
    have := kk_two n
    omega
  have b2 : ∑ t ∈ Finset.Ico (n - kk n) n, E0 ν (fun ω : Rec R m n => mU m t (sig ω) ^ 2) ≤
      kk n * bβ m n := by
    refine (Finset.sum_le_sum fun t ht => E0_mU_sq hν (Finset.mem_Ico.1 ht).2.le).trans (le_of_eq ?_)
    have := kk_two n
    rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, show n - (n - kk n) = kk n by omega]
  have b3 := count_four (R := R) hm hn hν
  have b4 := count_lln (R := R) hm hn hν (le_refl n)
  rw [← pairs_eq] at b4
  have b5 : (∑ t ∈ Finset.range n, E0 ν fun ω : Rec R m n => mU m t (sig ω) ^ 4) *
      (gδ (pairs m n) ^ 2 * pairs m n)⁻¹ ≤
      ((128 + 32 * r1 i) * r3 i + 2560 * (1 + r1 i) * r2 i) * √(r3 i) * pairs m n := by
    have hq : gδ (pairs m n) ^ 2 = √(r3 i) := Real.sq_sqrt (Real.sqrt_nonneg _)
    have hr30 : 0 < r3 i := by simp only [hr3]; positivity
    have hq2 : √(r3 i) * √(r3 i) * √(pairs m n) = 1 := by
      rw [Real.mul_self_sqrt hr30.le]
      simp only [hr3]
      exact one_div_mul_cancel (Real.sqrt_pos.2 hH).ne'
    rw [hq, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    refine b3.trans (le_of_eq ?_)
    have hs := Real.mul_self_sqrt hH.le
    change ((128 + 32 * r1 i) * r3 i + 2560 * (1 + r1 i) * r2 i) *
      (pairs m n * √(pairs m n)) = _
    generalize (128 + 32 * r1 i) * r3 i + 2560 * (1 + r1 i) * r2 i = X
    linear_combination (-X * pairs m n * √(pairs m n)) * hq2 +
      X * pairs m n * √(r3 i) * √(r3 i) * hs
  linarith

end MartingalePowerUnknownTickSizesSynthesis
