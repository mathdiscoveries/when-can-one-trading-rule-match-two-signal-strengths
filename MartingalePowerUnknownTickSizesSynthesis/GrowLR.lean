/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module


public import MartingalePowerUnknownTickSizesSynthesis.GrowOK

/-!
# With growing memory the likelihood ratio is close to an exponential of the evidence
-/

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace MartingalePowerUnknownTickSizesSynthesis

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators Classical NNReal ENNReal

/-! ### Elementary inequalities -/

theorem tanh_close (y : ℝ) : |Real.tanh y - y| ≤ y ^ 2 ∧ |Real.tanh y| ≤ |y| := by
  have key : ∀ y : ℝ, 0 ≤ y → y - y ^ 2 ≤ Real.tanh y ∧ Real.tanh y ≤ y ∧ 0 ≤ Real.tanh y := by
    intro y hy
    have hc := Real.cosh_pos y
    have h1 : Real.tanh y ≤ y := by
      rw [Real.tanh_eq_sinh_div_cosh, div_le_iff₀ hc]
      have hm : MonotoneOn (fun y => y * Real.cosh y - Real.sinh y) (Set.Ici 0) := by
        refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop) fun x hx => ?_
        rw [interior_Ici] at hx
        have : HasDerivAt (fun y => y * Real.cosh y - Real.sinh y)
            (1 * Real.cosh x + x * Real.sinh x - Real.cosh x) x :=
          ((hasDerivAt_id x).mul (Real.hasDerivAt_cosh x)).sub (Real.hasDerivAt_sinh x)
        rw [this.deriv]
        have := mul_nonneg (le_of_lt hx) (Real.sinh_nonneg_iff.2 (le_of_lt hx))
        linarith
      have := hm (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hy) hy
      simp at this
      linarith
    have h2 : 0 ≤ Real.tanh y := by
      rw [Real.tanh_eq_sinh_div_cosh]; exact div_nonneg (Real.sinh_nonneg_iff.2 hy) hc.le
    refine ⟨?_, h1, h2⟩
    rw [Real.tanh_eq_sinh_div_cosh, le_div_iff₀ hc, Real.sinh_eq, Real.cosh_eq]
    have e1 := Real.add_one_le_exp (2 * y)
    have e2 : Real.exp y = Real.exp (2 * y) * Real.exp (-y) := by rw [← Real.exp_add]; congr 1; ring
    have e3 := Real.exp_pos (-y)
    rw [e2]
    have : (y - y ^ 2) * (Real.exp (2 * y) + 1) ≤ Real.exp (2 * y) - 1 := by
      rcases le_or_gt y 1 with h | h
      · nlinarith [mul_nonneg hy (sub_nonneg.2 h), pow_nonneg hy 2, pow_nonneg hy 3,
          mul_nonneg (mul_nonneg hy hy) (sub_nonneg.2 h),
          mul_nonneg (by nlinarith : 0 ≤ 1 - y + y ^ 2) (by linarith : 0 ≤ Real.exp (2 * y) - (2 * y + 1))]
      · nlinarith [Real.exp_pos (2 * y), mul_nonneg hy (sub_nonneg.2 h.le)]
    nlinarith
  rcases le_total 0 y with hy | hy
  · obtain ⟨h1, h2, h3⟩ := key y hy
    rw [abs_of_nonneg h3, abs_of_nonneg hy, abs_of_nonpos (by linarith)]
    exact ⟨by linarith, h2⟩
  · obtain ⟨h1, h2, h3⟩ := key (-y) (by linarith)
    rw [Real.tanh_neg] at h1 h2 h3
    rw [abs_of_nonpos (by linarith : Real.tanh y ≤ 0), abs_of_nonpos hy, abs_of_nonneg (by linarith)]
    exact ⟨by nlinarith, by linarith⟩

theorem exp_le_one_add {y θ : ℝ} (h : |y| ≤ θ) (hθ : θ ≤ 1 / 2) :
    Real.exp (y - (1 / 2 + 2 * θ) * y ^ 2) ≤ 1 + y := by
  have h0 := abs_nonneg y
  have h1 := Real.abs_log_sub_add_sum_range_le (x := -y) (by rw [abs_neg]; linarith) 2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, abs_neg, sub_neg_eq_add] at h1
  have h2 : |y| ^ 3 / (1 - |y|) ≤ 2 * θ * y ^ 2 := by
    rw [div_le_iff₀ (by linarith), ← sq_abs y]
    nlinarith [mul_nonneg (sq_nonneg |y|) (sub_nonneg.2 h), mul_nonneg (mul_nonneg (sq_nonneg |y|)
      (h0.trans h)) (by linarith : 0 ≤ 1 - 2 * |y|)]
  norm_num at h1
  have h3 := (abs_le.1 (h1.trans h2)).1
  have h4 : 0 < 1 + y := by linarith [neg_abs_le y]
  rw [← Real.le_log_iff_exp_le h4]
  linarith

variable {R : Finset ℝ} {m n : ℕ} {ν : {r // r ∈ R} → ℝ}

/-- The mean square of a predictable sum of signs. -/
theorem E0_msum_sq (N : ℕ) (hN : N ≤ n) {a : ℕ → (ℕ → Bool) → ℝ}
    (ha : ∀ t, DepBelow (m + t) (a t)) :
    E0 ν (fun ω : Rec R m n => (∑ t ∈ Finset.range N, a t (sig ω) * mS m t (sig ω)) ^ 2) =
      ∑ t ∈ Finset.range N, E0 ν fun ω : Rec R m n => a t (sig ω) ^ 2 := by
  rw [E0_orth_sum]
  · refine Finset.sum_congr rfl fun t _ => E0_congr fun ω => ?_
    linear_combination a t (sig ω) ^ 2 * mS_sq m t (sig ω)
  · intro s s' hs hs'
    have e : ∀ x : ℕ → Bool, a s x * mS m s x * (a s' x * mS m s' x) =
        (a s x * mS m s x * a s' x) * mS m s' x := fun x => by ring
    simp only [e]
    exact E0_mS (F := fun x => a s x * mS m s x * a s' x) (by omega)
      ((((ha s).inv (by omega)).mul (mS_inv (by omega))).mul ((ha s').inv le_rfl))

/-- The predictable tilt of tick `t`. -/
def xt (m : ℕ) (θ : ℝ) (t : ℕ) (x : ℕ → Bool) : ℝ := θ * Real.tanh (lam θ * mU m t x)

theorem xt_dep (m : ℕ) (θ : ℝ) (t : ℕ) : DepBelow (m + t) (xt m θ t) := fun x y h => by
  have h1 : mU m t x = mU m t y := mU_dep (p := m + t) (by omega) x y h
  simp only [xt, h1]

theorem xt_bounds {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1 / 2) (t : ℕ) (x : ℕ → Bool) :
    |xt m θ t x| ≤ θ ∧ xt m θ t x ^ 2 ≤ θ ^ 4 * (1 + 2 * θ ^ 2) ^ 2 * mU m t x ^ 2 ∧
      (θ ^ 2 * mU m t x - xt m θ t x) ^ 2 ≤
        32 * θ ^ 6 * mU m t x ^ 4 + 8 * θ ^ 8 * mU m t x ^ 2 := by
  set U := mU m t x
  obtain ⟨l0, l1⟩ := lam_bounds h0 h1
  have l2 := abs_le.1 (lam_close h0 h1)
  obtain ⟨t1, t2⟩ := tanh_close (lam θ * U)
  unfold xt
  refine ⟨?_, ?_, ?_⟩
  · rw [abs_mul, abs_of_nonneg h0]
    exact mul_le_of_le_one_right h0 (Real.abs_tanh_lt_one _).le
  · have a1 : Real.tanh (lam θ * U) ^ 2 ≤ (lam θ * U) ^ 2 := sq_le_sq.2 t2
    have a2 : lam θ ^ 2 ≤ (θ * (1 + 2 * θ ^ 2)) ^ 2 := pow_le_pow_left₀ l0 (by nlinarith) 2
    calc (θ * Real.tanh (lam θ * U)) ^ 2 = θ ^ 2 * Real.tanh (lam θ * U) ^ 2 := by ring
      _ ≤ θ ^ 2 * (lam θ * U) ^ 2 := by gcongr
      _ = θ ^ 2 * (lam θ ^ 2 * U ^ 2) := by ring
      _ ≤ θ ^ 2 * ((θ * (1 + 2 * θ ^ 2)) ^ 2 * U ^ 2) := by gcongr
      _ = _ := by ring
  · have b1 : (lam θ * U) ^ 2 ≤ 4 * θ ^ 2 * U ^ 2 := by
      have := pow_le_pow_left₀ l0 l1 2
      calc (lam θ * U) ^ 2 = lam θ ^ 2 * U ^ 2 := by ring
        _ ≤ (2 * θ) ^ 2 * U ^ 2 := by gcongr
        _ = _ := by ring
    have b2 : |(lam θ - θ) * U| ≤ 2 * θ ^ 3 * |U| := by
      rw [abs_mul]; gcongr; exact lam_close h0 h1
    have b3 : |θ ^ 2 * U - θ * Real.tanh (lam θ * U)| ≤ 4 * θ ^ 3 * U ^ 2 + 2 * θ ^ 4 * |U| := by
      have e : θ ^ 2 * U - θ * Real.tanh (lam θ * U) =
          θ * (-(Real.tanh (lam θ * U) - lam θ * U) - (lam θ - θ) * U) := by ring
      rw [e, abs_mul, abs_of_nonneg h0]
      have := abs_sub (-(Real.tanh (lam θ * U) - lam θ * U)) ((lam θ - θ) * U)
      rw [abs_neg] at this
      calc _ ≤ θ * (4 * θ ^ 2 * U ^ 2 + 2 * θ ^ 3 * |U|) := by gcongr; linarith
        _ = _ := by ring
    rw [← sq_abs]
    refine (pow_le_pow_left₀ (abs_nonneg _) b3 2).trans ?_
    calc (4 * θ ^ 3 * U ^ 2 + 2 * θ ^ 4 * |U|) ^ 2 ≤
          2 * (4 * θ ^ 3 * U ^ 2) ^ 2 + 2 * (2 * θ ^ 4 * |U|) ^ 2 := by
          linarith [sq_nonneg (4 * θ ^ 3 * U ^ 2 - 2 * θ ^ 4 * |U|),
            add_sq (4 * θ ^ 3 * U ^ 2) (2 * θ ^ 4 * |U|),
            sub_sq (4 * θ ^ 3 * U ^ 2) (2 * θ ^ 4 * |U|)]
      _ = 32 * θ ^ 6 * U ^ 4 + 8 * θ ^ 8 * |U| ^ 2 := by ring
      _ = _ := by rw [sq_abs]

/-- The evidence of the growing-memory grid, as a sum over ticks. -/
def gZ (m n : ℕ) (x : ℕ → Bool) : ℝ := ∑ t ∈ Finset.range n, gw m n t x * mS m t x

/-- The size of the error in the exponent. -/
def Ex (m n : ℕ) (θ u : ℝ) (x : ℕ → Bool) : ℝ :=
  |u * gZ m n x - ∑ t ∈ Finset.range n, xt m θ t x * mS m t x| +
    4 * u ^ 2 * (|mQ m n x - pairs m n| / pairs m n) + 7 * θ * u ^ 2

/-- The likelihood ratio is at least the exponential weight, up to the error. -/
theorem LR_lower {θ u : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1 / 2) (hH : 0 < pairs m n)
    (hu : u ^ 2 = θ ^ 4 * pairs m n) (ω : Rec R m n) :
    Real.exp (u * gZ m n (sig ω) - u ^ 2 / 2) * Real.exp (-Ex m n θ u (sig ω)) ≤ LR θ ω := by
  rw [LR_prod (by rw [abs_of_nonneg h0]; linarith), ← Real.exp_add]
  set x := sig ω
  have a1 : Real.exp (∑ t ∈ Finset.range n, (xt m θ t x * mS m t x -
      (1 / 2 + 2 * θ) * xt m θ t x ^ 2)) ≤ ∏ t ∈ Finset.range n, (1 + xt m θ t x * mS m t x) := by
    rw [Real.exp_sum]
    refine Finset.prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le) fun t _ => ?_
    have hs : |mS m t x| = 1 := by unfold mS sgn; split_ifs <;> simp
    have h2 := exp_le_one_add (y := xt m θ t x * mS m t x) (θ := θ)
      (by rw [abs_mul, hs, mul_one]; exact (xt_bounds h0 h1 t x).1) h1
    have h3 : (xt m θ t x * mS m t x) ^ 2 = xt m θ t x ^ 2 := by
      linear_combination xt m θ t x ^ 2 * mS_sq m t x
    rwa [h3] at h2
  refine le_trans (Real.exp_le_exp.2 ?_) a1
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  have a2 : ∑ t ∈ Finset.range n, xt m θ t x ^ 2 ≤ θ ^ 4 * (1 + 2 * θ ^ 2) ^ 2 * mQ m n x := by
    rw [mQ, Finset.mul_sum]
    exact Finset.sum_le_sum fun t _ => (xt_bounds h0 h1 t x).2.1
  have hq0 := mQ_nonneg m n x
  have a3 : (1 / 2 + 2 * θ) * (1 + 2 * θ ^ 2) ^ 2 ≤ 1 / 2 + 7 * θ := by
    have : (1 + 2 * θ ^ 2) ^ 2 ≤ 1 + 5 / 2 * θ := by
      nlinarith [mul_nonneg h0 (sub_nonneg.2 h1), mul_nonneg (mul_nonneg h0 h0) (sub_nonneg.2 h1),
        mul_nonneg (mul_nonneg (mul_nonneg h0 h0) h0) (sub_nonneg.2 h1)]
    calc _ ≤ (1 / 2 + 2 * θ) * (1 + 5 / 2 * θ) := by gcongr
      _ ≤ _ := by nlinarith [mul_nonneg h0 (sub_nonneg.2 h1)]
  have a4 : (1 / 2 + 2 * θ) * ∑ t ∈ Finset.range n, xt m θ t x ^ 2 ≤
      θ ^ 4 * ((1 / 2 + 7 * θ) * mQ m n x) := by
    calc _ ≤ (1 / 2 + 2 * θ) * (θ ^ 4 * (1 + 2 * θ ^ 2) ^ 2 * mQ m n x) := by gcongr
      _ = θ ^ 4 * (((1 / 2 + 2 * θ) * (1 + 2 * θ ^ 2) ^ 2) * mQ m n x) := by ring
      _ ≤ _ := by gcongr
  have a5 : θ ^ 4 * ((1 / 2 + 7 * θ) * mQ m n x) ≤ u ^ 2 / 2 + 7 * θ * u ^ 2 +
      4 * u ^ 2 * (|mQ m n x - pairs m n| / pairs m n) := by
    have e : 4 * u ^ 2 * (|mQ m n x - pairs m n| / pairs m n) =
        4 * θ ^ 4 * |mQ m n x - pairs m n| := by rw [hu]; field_simp
    rw [e, hu]
    have q1 := le_abs_self (mQ m n x - pairs m n)
    have q2 : (1 / 2 + 7 * θ) * (mQ m n x - pairs m n) ≤ 4 * |mQ m n x - pairs m n| := by
      calc _ ≤ (1 / 2 + 7 * θ) * |mQ m n x - pairs m n| := by gcongr
        _ ≤ _ := by gcongr; linarith
    have q3 : 0 ≤ θ ^ 4 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left q2 q3]
  have a6 := le_abs_self (u * gZ m n x - ∑ t ∈ Finset.range n, xt m θ t x * mS m t x)
  unfold Ex
  linarith

theorem Ex_nonneg {θ u : ℝ} (h0 : 0 ≤ θ) (hH : 0 < pairs m n) (x : ℕ → Bool) :
    0 ≤ Ex m n θ u x := by unfold Ex; positivity

/-- From the one-sided bound to the distance in mean. -/
theorem E0_dist_le (hν : IsLaw ν) {L ℓ e : Rec R m n → ℝ} (hℓ : ∀ ω, 0 ≤ ℓ ω) (he : ∀ ω, 0 ≤ e ω)
    (hL : E0 ν L = 1) (h : ∀ ω, ℓ ω * Real.exp (-e ω) ≤ L ω) :
    E0 ν (fun ω => |L ω - ℓ ω|) ≤
      2 * (√(E0 ν fun ω => ℓ ω ^ 2) * √(E0 ν e)) + (1 - E0 ν ℓ) := by
  have hpt : ∀ ω, |L ω - ℓ ω| ≤ 2 * (ℓ ω * √(e ω)) + (L ω - ℓ ω) := fun ω => by
    have h1 : ℓ ω - L ω ≤ ℓ ω * √(e ω) := by
      have h2 : 1 - Real.exp (-e ω) ≤ √(e ω) := by
        rcases le_or_gt (e ω) 1 with h3 | h3
        · have := Real.add_one_le_exp (-e ω)
          have h4 : e ω ≤ √(e ω) := Real.le_sqrt_of_sq_le (by nlinarith [he ω])
          linarith
        · have := Real.exp_pos (-e ω)
          have h4 : 1 ≤ √(e ω) := Real.one_le_sqrt.2 h3.le
          linarith
      nlinarith [h ω, hℓ ω]
    have h5 : 0 ≤ ℓ ω * √(e ω) := mul_nonneg (hℓ ω) (Real.sqrt_nonneg _)
    rcases le_total (ℓ ω) (L ω) with h6 | h6
    · rw [abs_of_nonneg (by linarith)]; linarith
    · rw [abs_of_nonpos (by linarith)]; linarith
  refine (E0_mono hν hpt).trans ?_
  rw [E0_add, E0_mul_left, E0_sub, hL]
  have h7 := E0_mul_le hν ℓ fun ω => √(e ω)
  have h8 : (fun ω => √(e ω) ^ 2) = e := funext fun ω => Real.sq_sqrt (he ω)
  rw [h8] at h7
  linarith

/-- The mean error in the exponent. -/
theorem E0_Ex (hν : IsLaw ν) {θ u b w l ξ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1 / 2) (hH : 0 < pairs m n)
    (hu : u = θ ^ 2 * √(pairs m n)) (hub : u ≤ b)
    (hw : E0 ν (fun ω : Rec R m n => drp m n (sig ω)) ≤ w * pairs m n)
    (hl : E0 ν (fun ω : Rec R m n => |mQ m n (sig ω) - pairs m n|) ≤ l * pairs m n)
    (hξ : ∑ t ∈ Finset.range n, E0 ν (fun ω : Rec R m n => mU m t (sig ω) ^ 4) ≤
      ξ * (pairs m n * √(pairs m n))) :
    E0 ν (fun ω : Rec R m n => Ex m n θ u (sig ω)) ≤
      √(2 * b ^ 2 * w + 2 * (32 * b ^ 3 * ξ + 8 * b ^ 4 * (1 + l) * (1 / √(pairs m n)) ^ 2)) +
        4 * b ^ 2 * l + 7 * θ * b ^ 2 := by
  set H := pairs m n with hHd
  have hs := Real.mul_self_sqrt hH.le
  have hs0 : 0 < √H := Real.sqrt_pos.2 hH
  have hu0 : 0 ≤ u := by rw [hu]; positivity
  have hb0 : 0 ≤ b := hu0.trans hub
  have hw0 : 0 ≤ w := by
    have := (E0_nonneg hν fun ω : Rec R m n => drp_nonneg m n (sig ω)).trans hw
    by_contra hc
    nlinarith [not_le.1 hc]
  have hl0 : 0 ≤ l := by
    have := (E0_nonneg hν fun ω : Rec R m n => abs_nonneg (mQ m n (sig ω) - H)).trans hl
    by_contra hc
    nlinarith [not_le.1 hc]
  have hξ0 : 0 ≤ ξ := by
    have : 0 ≤ ∑ t ∈ Finset.range n, E0 ν (fun ω : Rec R m n => mU m t (sig ω) ^ 4) :=
      Finset.sum_nonneg fun t _ => E0_nonneg hν fun ω => by positivity
    have := this.trans hξ
    by_contra hc
    nlinarith [not_le.1 hc, mul_pos hH hs0]
  have hQ : ∑ t ∈ Finset.range n, E0 ν (fun ω : Rec R m n => mU m t (sig ω) ^ 2) ≤ (1 + l) * H := by
    rw [← E0_sum]
    have : E0 ν (fun ω : Rec R m n => ∑ t ∈ Finset.range n, mU m t (sig ω) ^ 2) ≤
        E0 ν fun ω : Rec R m n => H + |mQ m n (sig ω) - H| := E0_mono hν fun ω => by
      have := le_abs_self (mQ m n (sig ω) - H)
      change mQ m n (sig ω) ≤ _
      linarith
    rw [E0_add, E0_const hν] at this
    linarith
  -- the martingale part
  have m1 : E0 ν (fun ω : Rec R m n => (u * gZ m n (sig ω) -
      ∑ t ∈ Finset.range n, xt m θ t (sig ω) * mS m t (sig ω)) ^ 2) ≤
      2 * b ^ 2 * w + 2 * (32 * b ^ 3 * ξ + 8 * b ^ 4 * (1 + l) * (1 / √H) ^ 2) := by
    have e1 : ∀ x : ℕ → Bool, u * gZ m n x - ∑ t ∈ Finset.range n, xt m θ t x * mS m t x =
        ∑ t ∈ Finset.range n, (u * gw m n t x - xt m θ t x) * mS m t x := fun x => by
      rw [gZ, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun t _ => by ring
    simp only [e1]
    rw [E0_msum_sq n le_rfl (a := fun t x => u * gw m n t x - xt m θ t x) fun t x y h => by
      simp only [gw_dep m n t x y h, xt_dep m θ t x y h]]
    have e2 : ∀ t, ∀ ω : Rec R m n, (u * gw m n t (sig ω) - xt m θ t (sig ω)) ^ 2 ≤
        2 * u ^ 2 / H * (if keep m n t (sig ω) then 0 else mU m t (sig ω) ^ 2) +
          2 * (32 * θ ^ 6 * mU m t (sig ω) ^ 4 + 8 * θ ^ 8 * mU m t (sig ω) ^ 2) := fun t ω => by
      set U := mU m t (sig ω) with hU
      have q := (xt_bounds (m := m) h0 h1 t (sig ω)).2.2
      have q1 : θ ^ 2 * U = u * (U / √H) := by rw [hu]; field_simp
      have q2 : (gw m n t (sig ω) - U / √H) ^ 2 = (if keep m n t (sig ω) then 0 else U ^ 2) / H := by
        unfold gw
        split_ifs
        · simp [hU, hHd]
        · rw [zero_sub, neg_sq, div_pow, Real.sq_sqrt hH.le]
      have q3 : (u * gw m n t (sig ω) - xt m θ t (sig ω)) ^ 2 ≤
          2 * (u ^ 2 * (gw m n t (sig ω) - U / √H) ^ 2) +
            2 * (θ ^ 2 * U - xt m θ t (sig ω)) ^ 2 := by
        rw [q1]
        nlinarith [sq_nonneg (u * (gw m n t (sig ω) - U / √H) - (u * (U / √H) - xt m θ t (sig ω)))]
      rw [q2] at q3
      refine q3.trans ?_
      have : 2 * (u ^ 2 * ((if keep m n t (sig ω) then 0 else U ^ 2) / H)) =
          2 * u ^ 2 / H * (if keep m n t (sig ω) then 0 else U ^ 2) := by ring
      rw [this]
      gcongr
    refine (Finset.sum_le_sum fun t _ => E0_mono hν (e2 t)).trans ?_
    simp only [E0_add, E0_mul_left]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, ← E0_sum]
    have b1 : 2 * u ^ 2 / H * E0 ν (fun ω : Rec R m n => drp m n (sig ω)) ≤ 2 * b ^ 2 * w := by
      calc _ ≤ 2 * u ^ 2 / H * (w * H) := by gcongr
        _ = 2 * u ^ 2 * w := by field_simp
        _ ≤ _ := by gcongr
    have c1 : θ ^ 6 * (H * √H) = u ^ 3 := by rw [hu]; linear_combination (-θ ^ 6 * √H) * hs
    have c2 : θ ^ 8 * H = u ^ 4 * (1 / √H) ^ 2 := by
      have hs4 : √H ^ 4 = H ^ 2 := by
        calc √H ^ 4 = (√H * √H) ^ 2 := by ring
          _ = _ := by rw [hs]
      rw [div_pow, Real.sq_sqrt hH.le, hu, mul_pow, hs4]
      field_simp
    have b2 : 32 * θ ^ 6 * ∑ t ∈ Finset.range n, E0 ν (fun ω : Rec R m n => mU m t (sig ω) ^ 4) ≤
        32 * b ^ 3 * ξ := by
      calc _ ≤ 32 * θ ^ 6 * (ξ * (H * √H)) := by gcongr
        _ = 32 * u ^ 3 * ξ := by rw [← c1]; ring
        _ ≤ _ := by gcongr
    have b3 : 8 * θ ^ 8 * ∑ t ∈ Finset.range n, E0 ν (fun ω : Rec R m n => mU m t (sig ω) ^ 2) ≤
        8 * b ^ 4 * (1 + l) * (1 / √H) ^ 2 := by
      calc _ ≤ 8 * θ ^ 8 * ((1 + l) * H) := by gcongr
        _ = 8 * u ^ 4 * (1 + l) * (1 / √H) ^ 2 := by linear_combination 8 * (1 + l) * c2
        _ ≤ _ := by gcongr
    change 2 * u ^ 2 / H * E0 ν (fun ω : Rec R m n => drp m n (sig ω)) + _ ≤ _
    linarith
  unfold Ex
  simp only [div_eq_mul_inv |_| _]
  rw [E0_add, E0_add, E0_mul_left, E0_mul_right, E0_const hν]
  have m2 := (E0_abs_le_sqrt hν _).trans (Real.sqrt_le_sqrt m1)
  have m3 : 4 * u ^ 2 * (E0 ν (fun ω : Rec R m n => |mQ m n (sig ω) - pairs m n|) * (pairs m n)⁻¹) ≤
      4 * b ^ 2 * l := by
    have : E0 ν (fun ω : Rec R m n => |mQ m n (sig ω) - pairs m n|) * (pairs m n)⁻¹ ≤ l := by
      rw [← div_eq_mul_inv, div_le_iff₀ hH]; exact hl
    calc _ ≤ 4 * u ^ 2 * l := by gcongr
      _ ≤ _ := by gcongr
  have m4 : 7 * θ * u ^ 2 ≤ 7 * θ * b ^ 2 := by gcongr
  linarith

end MartingalePowerUnknownTickSizesSynthesis
