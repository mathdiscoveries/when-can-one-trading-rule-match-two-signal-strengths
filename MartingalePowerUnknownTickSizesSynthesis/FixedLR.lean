/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module


public import MartingalePowerUnknownTickSizesSynthesis.FixedGrid
public import MartingalePowerUnknownTickSizesSynthesis.GrowUnif
public import MartingalePowerUnknownTickSizesSynthesis.Weights

/-!
# At fixed memory the likelihood ratio is close to the product weight of the evidence
-/

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace MartingalePowerUnknownTickSizesSynthesis

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators Classical NNReal ENNReal

theorem lik_wgt {D : ℕ} {K : Set ℝ} (hK : IsCompact K) : Wgt K (lik (D := D)) where
  cont := continuous_lik
  nonneg u z := (lik_pos u z).le
  growth := by
    obtain ⟨b, hb0, hb⟩ := exists_amp_bound (D := D) hK
    refine ⟨1, b, zero_le_one, hb0, fun u hu z => ?_⟩
    rw [abs_of_pos (lik_pos u z), one_mul]
    refine (lik_le (hb u hu) z).trans ?_
    unfold ch
    rw [Finset.mul_sum, Real.exp_sum]
    refine Finset.prod_le_prod₀ (fun _ _ => (Real.cosh_pos _).le) fun i _ => ?_
    have h1 : Real.cosh (b * z i) ≤ Real.exp |b * z i| := by
      rw [← Real.cosh_abs, Real.cosh_eq]
      have := Real.exp_le_exp.2 (by linarith [abs_nonneg (b * z i)] : -|b * z i| ≤ |b * z i|)
      linarith
    rwa [abs_mul, abs_of_nonneg hb0] at h1

theorem cosh_le (x y : ℝ) : Real.cosh x ≤ Real.exp |x - y| * Real.cosh y := by
  rw [Real.cosh_eq, Real.cosh_eq]
  have h1 : Real.exp x ≤ Real.exp |x - y| * Real.exp y := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith [le_abs_self (x - y)])
  have h2 : Real.exp (-x) ≤ Real.exp |x - y| * Real.exp (-y) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith [neg_abs_le (x - y)])
  linarith

variable {R : Finset ℝ} {m n : ℕ}

/-- The signed count of a word on the ticks used by the grid. -/
def fM (m n : ℕ) (w : Fin m → Bool) (x : ℕ → Bool) : ℝ :=
  ∑ t ∈ Finset.range n, if kk n ≤ t ∧ t < n - kk n ∧ wd m x t = w then mS m t x else 0

theorem abs_mS (m t : ℕ) (x : ℕ → Bool) : |mS m t x| = 1 := by unfold mS sgn; split_ifs <;> simp

theorem mW_abs_le (w : Fin m → Bool) (x : ℕ → Bool) : |mW m w n x| ≤ n := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc _ ≤ ∑ t ∈ Finset.range n, (1 : ℝ) := Finset.sum_le_sum fun t _ => by
        split_ifs
        · rw [abs_mS]
        · rw [abs_zero]; exact zero_le_one
    _ = n := by simp

theorem fM_close (w : Fin m → Bool) (x : ℕ → Bool) : |mW m w n x - fM m n w x| ≤ 2 * kk n := by
  unfold mW fM
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have h1 : ∀ t ∈ Finset.range n, |(if wd m x t = w then mS m t x else 0) -
      (if kk n ≤ t ∧ t < n - kk n ∧ wd m x t = w then mS m t x else 0)| ≤
      (if t < kk n then 1 else 0) + if n - kk n ≤ t then (1 : ℝ) else 0 := fun t _ => by
    have hs := abs_mS m t x
    by_cases h1 : t < kk n
    · have h1' : ¬(kk n ≤ t ∧ t < n - kk n ∧ wd m x t = w) := by omega
      rw [ite_eq_right h1', ite_eq_left h1]
      split_ifs <;> simp [hs]
    by_cases h2 : n - kk n ≤ t
    · have h2' : ¬(kk n ≤ t ∧ t < n - kk n ∧ wd m x t = w) := by omega
      rw [ite_eq_right h2', ite_eq_right h1, ite_eq_left h2]
      split_ifs <;> simp [hs]
    rw [ite_eq_right h1, ite_eq_right h2]
    by_cases h3 : wd m x t = w
    · have hc : kk n ≤ t ∧ t < n - kk n ∧ wd m x t = w := ⟨not_lt.1 h1, not_le.1 h2, h3⟩
      rw [ite_eq_left hc, ite_eq_left h3]; simp
    · have : ¬(kk n ≤ t ∧ t < n - kk n ∧ wd m x t = w) := fun h => h3 h.2.2
      rw [ite_eq_right this, ite_eq_right h3]; simp
  refine (Finset.sum_le_sum h1).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_boole, Finset.sum_boole]
  have hk := kk_two n
  have c1 : ((Finset.range n).filter (fun t => t < kk n)).card ≤ kk n := by
    refine (Finset.card_le_card (t := Finset.range (kk n)) fun t ht => ?_).trans (by simp)
    simp only [Finset.mem_filter, Finset.mem_range] at ht ⊢; omega
  have c2 : ((Finset.range n).filter (fun t => n - kk n ≤ t)).card ≤ kk n := by
    refine (Finset.card_le_card (t := Finset.Ico (n - kk n) n) fun t ht => ?_).trans ?_
    · simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico] at ht ⊢; omega
    · rw [Nat.card_Ico]; omega
  have c1' : (((Finset.range n).filter (fun t => t < kk n)).card : ℝ) ≤ kk n := by exact_mod_cast c1
  have c2' : (((Finset.range n).filter (fun t => n - kk n ≤ t)).card : ℝ) ≤ kk n := by
    exact_mod_cast c2
  linarith

theorem fZ_eq (i : ℕ) (j : Fin (2 ^ m)) (ω : Rec R m i) :
    Zd (fG m) i ω j = fδ m i * fM m i (wen m j) (sig ω) := by
  unfold Zd fM
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun t ht => ?_
  have ht' : t < i := Finset.mem_range.1 ht
  have : atk (fun _ _ e => sgn e.2) t ω = mS m t (sig ω) := by
    unfold atk
    rw [dite_eq_left ht']
    exact (mS_sig ω ⟨t, ht'⟩).symm
  refine (congrArg (fw m i (wen m j) t (sig ω) * ·) this).trans ?_
  simp only [fw]
  split_ifs <;> simp

/-- The relation between the noise mean and the amplitude. -/
theorem signal_amp {u : ℝ} (hu : 0 ≤ u) (hn : 2 ≤ n) : ∃ q : ℝ, 1 ≤ q ∧ q ≤ 1 + 2 / n ∧
    signal m n u ^ 2 = amp (2 ^ m) u ^ 2 * (2 ^ m : ℕ) / n * q ^ 2 := by
  have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hn1 : (0 : ℝ) < n - 1 := by linarith
  set D : ℝ := ((2 ^ m : ℕ) : ℝ) with hD
  have hD0 : 0 < D := by positivity
  set p := √((n : ℝ) / (n - 1)) with hp
  have hp1 : 1 ≤ p := Real.one_le_sqrt.2 ((one_le_div hn1).2 (by linarith))
  have hpp : p * p = n / (n - 1) := Real.mul_self_sqrt (by positivity)
  have hp2 : p ≤ 1 + 2 / n := by
    have h3 : p * p ≤ 1 + 2 / n := by
      rw [hpp, div_le_iff₀ hn1]; field_simp; nlinarith
    nlinarith
  refine ⟨√p, Real.one_le_sqrt.2 hp1, ?_, ?_⟩
  · refine le_trans ?_ hp2
    exact Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
  · have hH : pairs m n = n * (n - 1) / (2 * D) := by rw [pairs, hD]; push_cast; ring
    have hH0 : 0 < pairs m n := by rw [hH]; positivity
    rw [signal, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), amp,
      Real.sq_sqrt (by positivity)]
    -- compare the two square roots
    have e1 : √(2 / D) * √(pairs m n) = n / D / p := by
      rw [← Real.sqrt_mul (by positivity), hH]
      have : 2 / D * (n * (n - 1) / (2 * D)) = (n / D / p) ^ 2 := by
        rw [div_pow, sq p, hpp]; field_simp
      rw [this, Real.sqrt_sq (by positivity)]
    have hs := Real.sqrt_pos.2 hH0
    rw [div_eq_iff hs.ne']
    change u = u * √(2 / D) * D / n * p * √(pairs m n)
    calc u = u * (n / D / p) * D / n * p := by field_simp
      _ = _ := by rw [← e1]; ring

/-- The total error in the logarithm of the likelihood ratio. -/
def fE (D g : ℝ) (n : ℕ) : ℝ :=
  16 * g ^ 4 * (1 / √n) ^ 2 + 3 * g ^ 2 * (1 / √n) ^ 2 +
    D * (16 * g ^ 3 * (1 / √n) + 2 * g * (1 / √n) + 2 * g * (kk n * (1 / √n)))

theorem fE_lim (D g : ℝ) : Tendsto (fE D g) atTop (𝓝 0) := by
  have h1 := inv_sqrt_lim
  have h2 : Tendsto (fun n : ℕ => (kk n : ℝ) * (1 / √(n : ℝ))) atTop (𝓝 0) := by
    have h3 := h1.sqrt
    rw [Real.sqrt_zero] at h3
    refine squeeze_zero (fun n => by positivity) (fun n => ?_) h3
    refine Real.le_sqrt_of_sq_le ?_
    rw [mul_pow, div_pow, Real.sq_sqrt (Nat.cast_nonneg _), one_pow, mul_one_div]
    exact kk_sq n
  have h4 := (((h1.pow 2).const_mul (16 * g ^ 4)).add ((h1.pow 2).const_mul (3 * g ^ 2))).add
    ((((h1.const_mul (16 * g ^ 3)).add (h1.const_mul (2 * g))).add (h2.const_mul (2 * g))).const_mul D)
  have h5 : 16 * g ^ 4 * (0 : ℝ) ^ 2 + 3 * g ^ 2 * 0 ^ 2 +
      D * (16 * g ^ 3 * 0 + 2 * g * 0 + 2 * g * 0) = 0 := by ring
  rw [h5] at h4
  exact h4

theorem log_quad {z : ℝ} (h0 : 0 ≤ z) (h1 : z ≤ 1 / 4) : |z + Real.log (1 - z)| ≤ 2 * z ^ 2 := by
  have l1 := Real.abs_log_sub_add_sum_range_le (x := z) (by rw [abs_of_nonneg h0]; linarith) 1
  simp only [Finset.sum_range_one, abs_of_nonneg h0, zero_add, pow_one, Nat.cast_zero, div_one,
    Nat.reduceAdd] at l1
  refine l1.trans ?_
  rw [div_le_iff₀ (by linarith)]
  nlinarith [sq_nonneg z]

theorem fixed_scalar {N θ D a g s q : ℝ} (h2 : 2 ≤ N) (hD : 0 ≤ D) (ha : 0 ≤ a) (hθ0 : 0 ≤ θ)
    (hθg : θ ≤ 2 * g * s) (hz : θ ^ 2 ≤ 1 / 4) (hag : a * √D ≤ g) (hq1 : 1 ≤ q)
    (hq2 : q ≤ 1 + 2 / N) (hqs : θ ^ 2 = a ^ 2 * D / N * q ^ 2) (hs2 : s ^ 2 = 1 / N) :
    |N / 2 * Real.log (1 - θ ^ 2) - -(D * a ^ 2 / 2)| ≤
      16 * g ^ 4 * s ^ 2 + 3 * g ^ 2 * s ^ 2 := by
  have hn0 : 0 < N := by linarith
  have h2n : 2 / N ≤ 1 := by rw [div_le_one hn0]; exact h2
  have hns : N * s ^ 2 = 1 := by rw [hs2]; field_simp
  have l3 := log_quad (sq_nonneg θ) hz
  have l4 : N / 2 * Real.log (1 - θ ^ 2) - -(D * a ^ 2 / 2) =
      N / 2 * (θ ^ 2 + Real.log (1 - θ ^ 2)) - 1 / 2 * (N * θ ^ 2 - D * a ^ 2) := by ring
  have l5 : N * θ ^ 2 - D * a ^ 2 = a ^ 2 * D * (q ^ 2 - 1) := by
    rw [hqs]; field_simp
  have l6 : 0 ≤ q ^ 2 - 1 := by nlinarith
  have l6' : q ^ 2 - 1 ≤ 6 / N := by
    have h3 : q ^ 2 ≤ (1 + 2 / N) ^ 2 := pow_le_pow_left₀ (by linarith) hq2 2
    have e : (1 + 2 / N) ^ 2 = 1 + 4 / N + 2 / N * (2 / N) := by ring
    have e2 : 2 / N * (2 / N) ≤ 1 * (2 / N) := mul_le_mul_of_nonneg_right h2n (by positivity)
    have e3 : 4 / N + 2 / N = 6 / N := by ring
    linarith
  have l7 : a ^ 2 * D ≤ g ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) hag 2
    rwa [mul_pow, Real.sq_sqrt hD] at this
  have hθ4 : θ ^ 4 ≤ (2 * g * s) ^ 4 := pow_le_pow_left₀ hθ0 hθg 4
  rw [l4, l5]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ N / 2), abs_mul,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
    abs_of_nonneg (mul_nonneg (by positivity) l6)]
  have m1 : N / 2 * |θ ^ 2 + Real.log (1 - θ ^ 2)| ≤ 16 * g ^ 4 * s ^ 2 := by
    calc _ ≤ N / 2 * (2 * (θ ^ 2) ^ 2) := mul_le_mul_of_nonneg_left l3 (by positivity)
      _ = N * θ ^ 4 := by ring
      _ ≤ N * (2 * g * s) ^ 4 := mul_le_mul_of_nonneg_left hθ4 hn0.le
      _ = 16 * g ^ 4 * s ^ 2 * (N * s ^ 2) := by ring
      _ = _ := by rw [hns, mul_one]
  have m2 : 1 / 2 * (a ^ 2 * D * (q ^ 2 - 1)) ≤ 3 * g ^ 2 * s ^ 2 := by
    calc _ ≤ 1 / 2 * (g ^ 2 * (6 / N)) := mul_le_mul_of_nonneg_left
          (mul_le_mul l7 l6' l6 (sq_nonneg g)) (by norm_num)
      _ = _ := by rw [hs2]; ring
  linarith

set_option maxHeartbeats 800000 in
/-- The likelihood ratio and the product weight of the evidence differ by at most the factor
`exp(fE)`, in both directions, for amplitudes at most `b` and large `n`. -/
theorem fixed_log {b u : ℝ} (hb0 : 0 ≤ b) (hu : 0 ≤ u) (hub : amp (2 ^ m) u ≤ b) (hn : 2 ≤ n)
    (hsm : 2 * (b * √((2 ^ m : ℕ) : ℝ)) * (1 / √(n : ℝ)) ≤ 1 / 2) (ω : Rec R m n) :
    LR (signal m n u) ω ≤ Real.exp (fE (2 ^ m : ℕ) (b * √((2 ^ m : ℕ) : ℝ)) n) *
        lik u (Zd (fG m) n ω) ∧
      lik u (Zd (fG m) n ω) ≤ Real.exp (fE (2 ^ m : ℕ) (b * √((2 ^ m : ℕ) : ℝ)) n) *
        LR (signal m n u) ω := by
  have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  set D : ℝ := ((2 ^ m : ℕ) : ℝ) with hD
  have hD0 : 0 < D := by positivity
  set g := b * √D with hg
  have hg0 : 0 ≤ g := by positivity
  set s := 1 / √(n : ℝ) with hs
  have hs0 : 0 < s := by positivity
  have hs2 : s ^ 2 = 1 / n := by rw [hs, div_pow, Real.sq_sqrt hn0.le, one_pow]
  have hns : (n : ℝ) * s ^ 2 = 1 := by rw [hs2]; field_simp
  set a := amp (2 ^ m) u with ha
  have ha0 : 0 ≤ a := amp_nonneg u
  obtain ⟨q, hq1, hq2, hqs⟩ := signal_amp (m := m) hu hn
  rw [← ha, ← hD] at hqs
  set θ := signal m n u with hθ
  have hθ0 : 0 ≤ θ := Real.sqrt_nonneg _
  have hδ : fδ m n = √D * s := by rw [fδ, Real.sqrt_div (by positivity), hs]; ring
  have hsD := Real.mul_self_sqrt hD0.le
  -- `θ = a √D s q`
  have hθe : θ = a * √D * s * q := by
    have h3 : θ ^ 2 = (a * √D * s * q) ^ 2 := by
      rw [hqs]; simp only [mul_pow, Real.sq_sqrt hD0.le, hs2]; ring
    exact (pow_left_inj₀ hθ0 (by positivity) (by norm_num)).1 h3
  have h2n : 2 / (n : ℝ) ≤ 1 := by rw [div_le_one hn0]; exact h2
  have hag : a * √D ≤ g := by rw [hg]; gcongr
  have hθg : θ ≤ 2 * g * s := by
    rw [hθe]
    calc a * √D * s * q ≤ g * s * 2 := by gcongr; linarith
      _ = _ := by ring
  have hθ1 : θ ≤ 1 / 2 := hθg.trans hsm
  have hlt : |θ| < 1 := by rw [abs_of_nonneg hθ0]; linarith
  -- the difference in each word
  have hw : ∀ w : Fin m → Bool, |lam θ * mW m w n (sig ω) - a * (fδ m n * fM m n w (sig ω))| ≤
      16 * g ^ 3 * s + 2 * g * s + 2 * g * (kk n * s) := fun w => by
    set M := mW m w n (sig ω)
    set M' := fM m n w (sig ω)
    have e : lam θ * M - a * (fδ m n * M') = (lam θ - θ) * M + (θ - a * √D * s) * M +
        a * √D * s * (M - M') := by rw [hδ]; ring
    rw [e]
    refine (abs_add_three _ _ _).trans ?_
    rw [abs_mul, abs_mul, abs_mul]
    have hM : |M| ≤ n := mW_abs_le w _
    have hMM : |M - M'| ≤ 2 * kk n := fM_close w _
    have t1 : |lam θ - θ| * |M| ≤ 16 * g ^ 3 * s := by
      calc _ ≤ 2 * θ ^ 3 * n := by gcongr; exact lam_close hθ0 hθ1
        _ ≤ 2 * (2 * g * s) ^ 3 * n := by gcongr
        _ = 16 * g ^ 3 * s * (n * s ^ 2) := by ring
        _ = _ := by rw [hns, mul_one]
    have t2 : |θ - a * √D * s| * |M| ≤ 2 * g * s := by
      have : θ - a * √D * s = a * √D * s * (q - 1) := by rw [hθe]; ring
      rw [this, abs_of_nonneg (mul_nonneg (by positivity) (by linarith))]
      calc _ ≤ g * s * (2 / n) * n := by gcongr; linarith
        _ = _ := by field_simp
    have t3 : |a * √D * s| * |M - M'| ≤ 2 * g * (kk n * s) := by
      rw [abs_of_nonneg (by positivity)]
      calc _ ≤ g * s * (2 * kk n) := by gcongr
        _ = _ := by ring
    linarith
  set η := 16 * g ^ 3 * s + 2 * g * s + 2 * g * (kk n * s) with hη
  -- the scalar factor
  have hz : θ ^ 2 ≤ 1 / 4 := by nlinarith
  have h1z : 0 < 1 - θ ^ 2 := by linarith
  have hκ : √(1 - θ ^ 2) ^ n = Real.exp (n / 2 * Real.log (1 - θ ^ 2)) := by
    rw [show (n : ℝ) / 2 * Real.log (1 - θ ^ 2) = n * (Real.log (1 - θ ^ 2) / 2) by ring,
      Real.exp_nat_mul, ← Real.log_sqrt h1z.le, Real.exp_log (Real.sqrt_pos.2 h1z)]
  have hlog : |n / 2 * Real.log (1 - θ ^ 2) - -(D * a ^ 2 / 2)| ≤
      16 * g ^ 4 * s ^ 2 + 3 * g ^ 2 * s ^ 2 :=
    fixed_scalar h2 hD0.le ha0 hθ0 hθg hz hag hq1 hq2 hqs hs2
  -- assemble
  have hcard : (Finset.univ : Finset (Fin m → Bool)).card = 2 ^ m := by simp
  have hlik : lik u (Zd (fG m) n ω) = Real.exp (-(D * a ^ 2 / 2)) *
      ∏ w : Fin m → Bool, Real.cosh (a * (fδ m n * fM m n w (sig ω))) := by
    rw [lik_eq, ch, ← Equiv.prod_comp (wen m)]
    congr 1
    · congr 1; rw [← ha, hD]; ring
    · exact Finset.prod_congr rfl fun j _ => by rw [fZ_eq]
  have hE : fE D g n = 16 * g ^ 4 * s ^ 2 + 3 * g ^ 2 * s ^ 2 + D * η := rfl
  have prod : ∀ f f' : (Fin m → Bool) → ℝ, (∀ w, |f w - f' w| ≤ η) →
      ∏ w, Real.cosh (f w) ≤ Real.exp (D * η) * ∏ w, Real.cosh (f' w) := fun f f' hf => by
    have e : Real.exp (D * η) = ∏ _w : Fin m → Bool, Real.exp η := by
      rw [Finset.prod_const, hcard, ← Real.exp_nat_mul]
    rw [e, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod₀ (fun _ _ => (Real.cosh_pos _).le) fun w _ => ?_
    refine (cosh_le _ (f' w)).trans ?_
    have := Real.cosh_pos (f' w)
    gcongr
    exact hf w
  have hl := abs_le.1 hlog
  rw [LR_eq hlt, hlik, hκ, hE]
  have pp1 : 0 ≤ ∏ w : Fin m → Bool, Real.cosh (lam θ * mW m w n (sig ω)) :=
    Finset.prod_nonneg fun _ _ => (Real.cosh_pos _).le
  have pp2 : 0 ≤ ∏ w : Fin m → Bool, Real.cosh (a * (fδ m n * fM m n w (sig ω))) :=
    Finset.prod_nonneg fun _ _ => (Real.cosh_pos _).le
  constructor
  · calc _ ≤ Real.exp (16 * g ^ 4 * s ^ 2 + 3 * g ^ 2 * s ^ 2 + -(D * a ^ 2 / 2)) *
          (Real.exp (D * η) * ∏ w : Fin m → Bool, Real.cosh (a * (fδ m n * fM m n w (sig ω)))) := by
          gcongr
          · linarith
          · exact prod _ _ hw
      _ = _ := by rw [Real.exp_add, Real.exp_add (_ + _) (D * η)]; ring
  · calc _ ≤ Real.exp (16 * g ^ 4 * s ^ 2 + 3 * g ^ 2 * s ^ 2 + n / 2 * Real.log (1 - θ ^ 2)) *
          (Real.exp (D * η) * ∏ w : Fin m → Bool, Real.cosh (lam θ * mW m w n (sig ω))) := by
          gcongr
          · linarith
          · exact prod _ _ fun w => by rw [abs_sub_comm]; exact hw w
      _ = _ := by rw [Real.exp_add, Real.exp_add (_ + _) (D * η)]; ring

/-- **The likelihood ratio at fixed memory.** It is close in mean to the product weight of the
evidence, uniformly over a compact set of positive strengths and over the magnitude law. -/
theorem fixed_LR (m : ℕ) (R : Finset ℝ) {K : Set ℝ} (hK : IsCompact K) (hpos : ∀ u ∈ K, 0 < u)
    {η : ℝ} (hη : 0 < η) : ∀ᶠ i in atTop, ∀ ν : {r // r ∈ R} → ℝ, IsLaw ν → ∀ u ∈ K,
      E0 ν (fun ω : Rec R m i => |LR (signal m i u) ω - lik u (Zd (fG m) i ω)|) ≤ η := by
  obtain ⟨b, hb0, hb⟩ := exists_amp_bound (D := 2 ^ m) hK
  set g := b * √((2 ^ m : ℕ) : ℝ) with hg
  have l1 := inv_sqrt_lim.const_mul (2 * g)
  rw [mul_zero] at l1
  have l2 : Tendsto (fun n => Real.exp (fE (2 ^ m : ℕ) g n) - 1) atTop (𝓝 0) := by
    have := ((Real.continuous_exp.tendsto 0).comp (fE_lim (2 ^ m : ℕ) g)).sub_const 1
    simpa using this
  filter_upwards [l1.eventually_le_const (show (0 : ℝ) < 1 / 2 by norm_num),
    l2.eventually_le_const hη, eventually_ge_atTop 2] with n h1 h2 h3 ν hν u hu
  have hpt : ∀ ω : Rec R m n, |LR (signal m n u) ω - lik u (Zd (fG m) n ω)| ≤
      (Real.exp (fE (2 ^ m : ℕ) g n) - 1) * LR (signal m n u) ω := fun ω => by
    obtain ⟨a1, a2⟩ := fixed_log hb0 (hpos u hu).le (hb u hu) h3 h1 ω
    rw [← hg] at a1 a2
    set E := Real.exp (fE (2 ^ m : ℕ) g n)
    set L := LR (signal m n u) ω
    set l := lik u (Zd (fG m) n ω)
    have hl0 : 0 < l := lik_pos _ _
    have hE0 : 0 < E := Real.exp_pos _
    have hL0 : 0 ≤ L := by
      by_contra hc
      nlinarith [mul_pos hE0 (neg_pos.2 (not_le.1 hc))]
    rw [abs_le]
    constructor
    · linarith
    · by_contra hc
      have hc' := not_le.1 hc
      -- `L - l > (E - 1) L` contradicts `l ≥ L / E ≥ (2 - E) L`
      have b2 : L / E ≤ l := by rw [div_le_iff₀ hE0]; linarith
      have b3 : (2 - E) * L ≤ L / E := by
        rw [le_div_iff₀ hE0]; nlinarith [mul_nonneg hL0 (sq_nonneg (E - 1))]
      linarith
  refine (E0_mono hν hpt).trans ?_
  rw [E0_mul_left, E0_LR hν, mul_one]
  exact h2

end MartingalePowerUnknownTickSizesSynthesis
