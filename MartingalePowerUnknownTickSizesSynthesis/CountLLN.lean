/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module


public import MartingalePowerUnknownTickSizesSynthesis.Moments
public import Mathlib.Analysis.SpecificLimits.Normed

/-!
# The law of large numbers for the signed counts, with growing memory
-/

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace MartingalePowerUnknownTickSizesSynthesis

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators Classical NNReal

variable {R : Finset ℝ} {m n : ℕ} {ν : {r // r ∈ R} → ℝ}

/-- The sum of the squared signed counts. -/
def mQ (m N : ℕ) (x : ℕ → Bool) : ℝ := ∑ t ∈ Finset.range N, mU m t x ^ 2

/-- The size of the error in the law of large numbers. -/
def lnE (r1 r2 r3 : ℝ) : ℝ :=
  4 * r3 + 8 * √r1 + 8 * r1 + 2 * √((64 * r1 + 32 * r2) * (1 + r1))

theorem pairs_eq (m n : ℕ) : pairs m n = n * (n - 1) * (1 / 2) ^ m / 2 := by
  rw [pairs, one_div, inv_pow]; field_simp

section one
variable (hm : 1 ≤ m) (hn : 2 ≤ n)
include hn

theorem sq_le_pairs : (n : ℝ) ^ 2 * (1 / 2) ^ m ≤ 4 * pairs m n := by
  have h1 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h2 : (0 : ℝ) < (1 / 2) ^ m := by positivity
  rw [pairs_eq]
  nlinarith [mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ n) (by linarith : (0 : ℝ) ≤ n - 2)) h2.le]

theorem pairs_pos : 0 < pairs m n := by
  have h1 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have := sq_le_pairs (m := m) hn
  have h3 : (0 : ℝ) < n ^ 2 * (1 / 2) ^ m := by positivity
  linarith

theorem pairs_le : pairs m n ≤ n ^ 2 * (1 / 2) ^ m := by
  have h1 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h2 : (0 : ℝ) < (1 / 2) ^ m := by positivity
  rw [pairs_eq]
  nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ n) h2.le, mul_pos (by positivity : (0:ℝ) < n ^ 2) h2]

include hm

theorem pow_ratio : (m : ℝ) ^ 2 / n ≤ m ^ 4 / n ∧ (m : ℝ) / n ≤ m ^ 4 / n := by
  have h1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  constructor
  · gcongr
    norm_num
  · have := pow_le_pow_right₀ h1 (show 1 ≤ 4 by norm_num)
    rw [pow_one] at this
    gcongr

theorem nβ_le : n * bβ m n ≤ 8 * pairs m n * (1 + m ^ 4 / n) := by
  have h0 := sq_le_pairs (m := m) hn
  have h1 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have e : n * bβ m n = 2 * (n ^ 2 * (1 / 2) ^ m) * (1 + m ^ 2 / n) := by
    unfold bβ; field_simp
  have h2 := (pow_ratio hm hn).1
  have h3 := (pairs_pos (m := m) hn).le
  rw [e]
  have h4 : (0 : ℝ) ≤ m ^ 2 / n := by positivity
  calc 2 * ((n : ℝ) ^ 2 * (1 / 2) ^ m) * (1 + m ^ 2 / n) ≤ 2 * (4 * pairs m n) * (1 + m ^ 4 / n) := by
        gcongr
    _ = _ := by ring

/-- **Law of large numbers for the squared counts.** -/
theorem count_lln (h : IsLaw ν) {N : ℕ} (hN : N ≤ n) :
    E0 ν (fun ω : Rec R m n => |mQ m N (sig ω) - N * (N - 1) * (1 / 2) ^ m / 2|) ≤
      lnE (m ^ 4 / n) √((1 / 2) ^ m) (1 / √(pairs m n)) * pairs m n := by
  set d : ℝ := (1 / 2) ^ m with hd
  have hd0 : 0 < d := by positivity
  set H := pairs m n with hH
  have hH0 : 0 < H := pairs_pos hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hNn : (N : ℝ) ≤ n := by exact_mod_cast hN
  have hnd : (n : ℝ) ^ 2 * d ≤ 4 * H := sq_le_pairs hn
  set r1 : ℝ := m ^ 4 / n with hr1
  have hr10 : 0 ≤ r1 := by positivity
  have hrm := pow_ratio hm hn
  -- pointwise decomposition
  have hpt : ∀ x : ℕ → Bool, |mQ m N x - N * (N - 1) * d / 2| ≤
      |∑ t ∈ Finset.range N, mJ m t x| + 2 * |∑ t ∈ Finset.range N, mP m t x| +
        (n * (m * d) + ∑ t ∈ Finset.range N, (2 * |mF m t (t - m) x * mE m t x| + mE m t x ^ 2)) := by
    intro x
    have e1 : ∀ t, mU m t x ^ 2 = mJ m t x + 2 * mP m t x + t * d +
        ((((t - m : ℕ) : ℝ) - t) * d + (2 * (mF m t (t - m) x * mE m t x) + mE m t x ^ 2)) :=
      fun t => by
        have q1 : mF m t (t - m) x ^ 2 = mJ m t x + (t - m : ℕ) * d + 2 * mP m t x := by
          rw [far_sq_eq, mN_eq]
        rw [mU_split]
        linear_combination q1
    have e2 : ∑ t ∈ Finset.range N, (t : ℝ) * d = N * (N - 1) * d / 2 := by
      rw [← Finset.sum_mul]
      have : ∑ t ∈ Finset.range N, (t : ℝ) = N * (N - 1) / 2 := by
        clear hNn hN
        induction N with
        | zero => simp
        | succ N ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
      rw [this]; ring
    have e3 : mQ m N x - N * (N - 1) * d / 2 = ∑ t ∈ Finset.range N, mJ m t x +
        2 * ∑ t ∈ Finset.range N, mP m t x + ∑ t ∈ Finset.range N, ((((t - m : ℕ) : ℝ) - t) * d +
          (2 * (mF m t (t - m) x * mE m t x) + mE m t x ^ 2)) := by
      rw [mQ, Finset.sum_congr rfl fun t _ => e1 t]
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at e2 ⊢
      rw [e2]; ring
    rw [e3]
    refine (abs_add_three _ _ _).trans ?_
    rw [abs_mul, abs_two]
    gcongr
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have e4 : ∀ t ∈ Finset.range N, |(((t - m : ℕ) : ℝ) - t) * d +
        (2 * (mF m t (t - m) x * mE m t x) + mE m t x ^ 2)| ≤
        m * d + (2 * |mF m t (t - m) x * mE m t x| + mE m t x ^ 2) := fun t _ => by
      have q1 : ((t - m : ℕ) : ℝ) ≤ t := by exact_mod_cast Nat.sub_le _ _
      have q2 : (t : ℝ) ≤ (t - m : ℕ) + m := by exact_mod_cast (by omega : t ≤ t - m + m)
      have q3 := abs_le.1 (le_refl |mF m t (t - m) x * mE m t x|)
      have q4 := sq_nonneg (mE m t x)
      rw [abs_le]
      constructor <;> nlinarith
    refine (Finset.sum_le_sum e4).trans ?_
    rw [Finset.sum_add_distrib]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    gcongr
  refine (E0_mono h fun ω => hpt (sig ω)).trans ?_
  rw [E0_add, E0_add, E0_mul_left, E0_add, E0_const h, E0_sum]
  -- the five pieces
  have b1 : E0 ν (fun ω : Rec R m n => |∑ t ∈ Finset.range N, mJ m t (sig ω)|) ≤
      4 * (1 / √H) * H := by
    refine (E0_abs_le_sqrt h _).trans ((Real.sqrt_le_sqrt (E0_sum_mJ_sq h hN)).trans ?_)
    have : (n : ℝ) * (4 * (n * (1 / 2) ^ m)) ≤ (4 * √H) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hH0.le]; rw [← hd]; nlinarith
    refine (Real.sqrt_le_sqrt this).trans ?_
    rw [Real.sqrt_sq (by positivity)]
    have : 4 * (1 / √H) * H = 4 * √H := by
      nth_rw 2 [← Real.mul_self_sqrt hH0.le]; field_simp
    rw [this]
  have hnβ := nβ_le hm hn
  rw [← hH, ← hr1] at hnβ
  have hb := bβ_nonneg m n
  have b2 : E0 ν (fun ω : Rec R m n => |∑ t ∈ Finset.range N, mP m t (sig ω)|) ≤
      √((64 * r1 + 32 * √d) * (1 + r1)) * H := by
    refine (E0_abs_le_sqrt h _).trans ((Real.sqrt_le_sqrt (E0_sum_mP_sq h hN)).trans ?_)
    rw [← hd]
    have : (n : ℝ) * (2 * m * (n * (d * bβ m n)) + n * (d * (√d * (n * bβ m n)))) ≤
        (√((64 * r1 + 32 * √d) * (1 + r1)) * H) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      have e : (n : ℝ) * (2 * m * (n * (d * bβ m n)) + n * (d * (√d * (n * bβ m n)))) =
          (n ^ 2 * d) * (n * bβ m n) * (2 * (m / n) + √d) := by field_simp
      rw [e]
      calc (n : ℝ) ^ 2 * d * (n * bβ m n) * (2 * (m / n) + √d) ≤
            4 * H * (8 * H * (1 + r1)) * (2 * r1 + √d) := by
            gcongr
            exact hrm.2
        _ = _ := by ring
    exact (Real.sqrt_le_sqrt this).trans (le_of_eq (Real.sqrt_sq (by positivity)))
  have b3 : (n : ℝ) * (m * d) ≤ 4 * r1 * H := by
    have e : (n : ℝ) * (m * d) = (n ^ 2 * d) * (m / n) := by field_simp
    rw [e]
    calc (n : ℝ) ^ 2 * d * (m / n) ≤ 4 * H * r1 := by gcongr; exact hrm.2
      _ = _ := by ring
  have b4 : ∑ t ∈ Finset.range N, E0 ν (fun ω : Rec R m n =>
      2 * |mF m t (t - m) (sig ω) * mE m t (sig ω)| + mE m t (sig ω) ^ 2) ≤
      (8 * √r1 + 4 * r1) * H := by
    have q : ∀ t ∈ Finset.range N, E0 ν (fun ω : Rec R m n =>
        2 * |mF m t (t - m) (sig ω) * mE m t (sig ω)| + mE m t (sig ω) ^ 2) ≤
        n * d * (2 * √(m ^ 2 / n) + m ^ 2 / n) := fun t ht => by
      have ht' := Finset.mem_range.1 ht
      rw [E0_add, E0_mul_left]
      have q1 := E0_mE_sq (R := R) (m := m) h (show t ≤ n by omega)
      have q2 : E0 ν (fun ω : Rec R m n => mF m t (t - m) (sig ω) ^ 2) ≤ n * d := by
        rw [E0_far_sq h (by omega)]
        gcongr; omega
      have q3 : E0 ν (fun ω : Rec R m n => |mF m t (t - m) (sig ω) * mE m t (sig ω)|) ≤
          n * d * √(m ^ 2 / n) := by
        have q4 := E0_mul_le h (fun ω : Rec R m n => |mF m t (t - m) (sig ω)|)
          fun ω => |mE m t (sig ω)|
        simp only [sq_abs, ← abs_mul] at q4
        refine q4.trans ?_
        calc _ ≤ √(n * d) * √(d * m ^ 2) := by gcongr
          _ = √((n * d) ^ 2 * (m ^ 2 / n)) := by
              rw [← Real.sqrt_mul (by positivity)]; congr 1; field_simp
          _ = _ := by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
      have q5 : d * (m : ℝ) ^ 2 = n * d * (m ^ 2 / n) := by field_simp
      rw [← hd, q5] at q1
      linarith
    refine (Finset.sum_le_sum q).trans ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    calc (N : ℝ) * (n * d * (2 * √(m ^ 2 / n) + m ^ 2 / n)) ≤
          n * (n * d * (2 * √r1 + r1)) := by gcongr; exacts [hrm.1, hrm.1]
      _ = (n ^ 2 * d) * (2 * √r1 + r1) := by ring
      _ ≤ (4 * H) * (2 * √r1 + r1) := by gcongr
      _ = _ := by ring
  unfold lnE
  linarith

/-- The sum of the fourth moments of the counts is of smaller order than `h ^ (3 / 2)`. -/
theorem count_four (h : IsLaw ν) :
    ∑ t ∈ Finset.range n, E0 ν (fun ω : Rec R m n => mU m t (sig ω) ^ 4) ≤
      ((128 + 32 * (m ^ 4 / n)) * (1 / √(pairs m n)) + 2560 * (1 + m ^ 4 / n) * √((1 / 2) ^ m)) *
        (pairs m n * √(pairs m n)) := by
  set d : ℝ := (1 / 2) ^ m with hd
  have hd0 : 0 < d := by positivity
  set H := pairs m n with hH
  have hH0 : 0 < H := pairs_pos hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hnd : (n : ℝ) ^ 2 * d ≤ 4 * H := sq_le_pairs hn
  set r1 : ℝ := m ^ 4 / n with hr1
  have hr10 : 0 ≤ r1 := by positivity
  have hnβ := nβ_le hm hn
  rw [← hH, ← hr1] at hnβ
  have hb := bβ_nonneg m n
  have h1 : H / n ≤ √H * √d := by
    have h2 : H ≤ n ^ 2 * d := pairs_le hn
    have h3 : √H ≤ n * √d := by
      refine (Real.sqrt_le_sqrt h2).trans ?_
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hn0.le]
    rw [div_le_iff₀ hn0]
    calc H = √H * √H := (Real.mul_self_sqrt hH0.le).symm
      _ ≤ √H * (n * √d) := by gcongr
      _ = _ := by ring
  calc _ ≤ ∑ t ∈ Finset.range n, d * (32 * n + 32 * n * (n * d) + 64 * (n * bβ m n) + 8 * m ^ 4) :=
        Finset.sum_le_sum fun t ht => E0_mU_four h (Finset.mem_range.1 ht).le
    _ = (n ^ 2 * d) * 32 + (n ^ 2 * d) * ((n ^ 2 * d) * 32 + 64 * (n * bβ m n)) / n +
        (n ^ 2 * d) * 8 * r1 := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hr1]; field_simp; ring
    _ ≤ (4 * H) * 32 + (4 * H) * ((4 * H) * 32 + 64 * (8 * H * (1 + r1))) / n + (4 * H) * 8 * r1 := by
        gcongr
    _ = H * (128 + 32 * r1) + H * (512 + 2048 * (1 + r1)) * (H / n) := by field_simp; ring
    _ ≤ H * (128 + 32 * r1) + H * (512 * (1 + r1) + 2048 * (1 + r1)) * (√H * √d) := by
        gcongr
        linarith
    _ = _ := by field_simp; ring

end one

/-- Memory, horizon and the mean number of matching pairs all tend to infinity. -/
structure Reg (m n : ℕ → ℕ) : Prop where
  m_top : Tendsto m atTop atTop
  n_top : Tendsto n atTop atTop
  h_top : Tendsto (fun i => pairs (m i) (n i)) atTop atTop

variable {ms ns : ℕ → ℕ}

theorem Reg.ev (h : Reg ms ns) : ∀ᶠ i in atTop, 1 ≤ ms i ∧ 2 ≤ ns i := 
  (h.m_top.eventually_ge_atTop 1).and (h.n_top.eventually_ge_atTop 2)

theorem Reg.d_lim (h : Reg ms ns) : Tendsto (fun i => √((1 / 2 : ℝ) ^ ms i)) atTop (𝓝 0) := by
  have := ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
    (by norm_num)).comp h.m_top).sqrt
  simpa using this

theorem Reg.h_lim (h : Reg ms ns) :
    Tendsto (fun i => 1 / √(pairs (ms i) (ns i))) atTop (𝓝 0) := by
  simp only [one_div]
  exact tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp h.h_top)

/-- The fourth power of the memory is of smaller order than the horizon. -/
theorem Reg.m_lim (h : Reg ms ns) : Tendsto (fun i => (ms i : ℝ) ^ 4 / ns i) atTop (𝓝 0) := by
  have h1 : Tendsto (fun i => √((ms i : ℝ) ^ 8 * (1 / 2) ^ ms i)) atTop (𝓝 0) := by
    have := ((tendsto_pow_const_mul_const_pow_of_abs_lt_one 8 (r := (1 / 2 : ℝ))
      (by rw [abs_of_pos] <;> norm_num)).comp h.m_top).sqrt
    simpa using this
  refine squeeze_zero' (Eventually.of_forall fun i => by positivity) ?_ h1
  filter_upwards [h.ev, h.h_top.eventually_ge_atTop 1] with i hi h2
  have h3 := h2.trans (pairs_le (m := ms i) hi.2)
  have hn0 : (0 : ℝ) < ns i := by exact_mod_cast (by omega : 0 < ns i)
  refine Real.le_sqrt_of_sq_le ?_
  rw [div_pow, div_le_iff₀ (by positivity)]
  have h4 : (0 : ℝ) ≤ (ms i : ℝ) ^ 8 := by positivity
  nlinarith

theorem Reg.lnE_lim (h : Reg ms ns) : Tendsto (fun i => lnE ((ms i : ℝ) ^ 4 / ns i)
    √((1 / 2) ^ ms i) (1 / √(pairs (ms i) (ns i)))) atTop (𝓝 0) := by
  have h1 : Continuous fun p : ℝ × ℝ × ℝ => lnE p.1 p.2.1 p.2.2 := by unfold lnE; fun_prop
  have h2 := (h1.tendsto (0, 0, 0)).comp (h.m_lim.prodMk_nhds (h.d_lim.prodMk_nhds h.h_lim))
  have h3 : lnE 0 0 0 = 0 := by simp [lnE]
  rw [h3] at h2
  exact h2

end MartingalePowerUnknownTickSizesSynthesis
