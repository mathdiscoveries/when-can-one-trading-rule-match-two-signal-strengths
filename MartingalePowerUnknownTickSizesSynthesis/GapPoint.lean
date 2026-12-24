/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module


public import MartingalePowerUnknownTickSizesSynthesis.GapUpper
public import MartingalePowerUnknownTickSizesSynthesis.GapLower

/-!
# The gain of a payoff with a small conditional mean, from above: the estimate
-/

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace MartingalePowerUnknownTickSizesSynthesis

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

theorem abs_exp_sub_one_le (q : ℝ) : |Real.exp q - 1| ≤ |q| * Real.exp |q| := by
  rcases le_total 0 q with hq | hq
  · rw [abs_of_nonneg hq, abs_of_nonneg (by linarith [Real.add_one_le_exp q])]
    have h1 := Real.add_one_le_exp (-q)
    have h2 : Real.exp q * Real.exp (-q) = 1 := by rw [← Real.exp_add]; simp
    nlinarith [Real.exp_pos q]
  · have h0 : Real.exp q ≤ 1 := Real.exp_le_one_iff.2 hq
    rw [abs_of_nonpos hq, abs_of_nonpos (by linarith)]
    have h1 := Real.add_one_le_exp q
    have h2 : 1 ≤ Real.exp (-q) := Real.one_le_exp (by linarith)
    nlinarith

variable {D : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {B A : Fin D → ℝ≥0 → Ω → ℝ}
  {α : ℝ}

/-- The multiplicative error made by dropping the increments of `A`. -/
def xA (B A : Fin D → ℝ≥0 → Ω → ℝ) (ρ : ℝ) (s : ℝ≥0) (v : Fin D → ℝ) (ω : Ω) : ℝ :=
  Real.exp (lin (Sum.elim B A) (dC 0 (fun i => √(1 - ρ ^ 2) * v i) s) ω) - 1

theorem dot_zB (ρ : ℝ) (s : ℝ≥0) (v : Fin D → ℝ) (ω : Ω) : ∑ i, v i * zB B A ρ s ω i =
    ∑ i, v i * evid B A ρ s ω i + ρ * ∑ i, v i * (B i 1 ω - B i s ω) := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [zB]; ring

theorem abs_dot_evid_le {a M : ℝ} (ha : 0 ≤ a) (ρ : ℝ) (s : ℝ≥0) (ε : Fin D → Bool) {ω : Ω}
    (hM : ∀ i, |evid B A ρ s ω i| ≤ M) : |∑ i, a * sg ε i * evid B A ρ s ω i| ≤ a * (D * M) := by
  refine (abs_dot_le a ha ε _).trans (mul_le_mul_of_nonneg_left ?_ ha)
  simpa using Finset.sum_le_card_nsmul Finset.univ (fun i => |evid B A ρ s ω i|) M fun i _ => hM i

theorem abs_dot_incr_le {a ρ : ℝ} (ha : 0 ≤ a) (hρ : |ρ| ≤ 1) (s : ℝ≥0) (ε : Fin D → Bool)
    (ω : Ω) : |ρ * ∑ i, a * sg ε i * (B i 1 ω - B i s ω)| ≤ a * ∑ i, |B i 1 ω - B i s ω| := by
  rw [abs_mul]
  have h1 := abs_dot_le a ha ε fun i => B i 1 ω - B i s ω
  calc _ ≤ 1 * |∑ i, a * sg ε i * (B i 1 ω - B i s ω)| :=
        mul_le_mul_of_nonneg_right hρ (abs_nonneg _)
    _ ≤ _ := by rw [one_mul]; exact h1

theorem exp_zB_sq_le {a ρ M : ℝ} (ha : 0 ≤ a) (hρ : |ρ| ≤ 1) (s : ℝ≥0) (ε : Fin D → Bool)
    {ω : Ω} (hM : ∀ i, |evid B A ρ s ω i| ≤ M) :
    Real.exp (∑ i, a * sg ε i * zB B A ρ s ω i) ^ 2 ≤
      Real.exp (2 * (a * (D * M))) * Real.exp (2 * a * ∑ i, |B i 1 ω - B i s ω|) := by
  rw [← Real.exp_add, ← Real.exp_nat_mul, Real.exp_le_exp, dot_zB]
  have h1 := (le_abs_self _).trans (abs_dot_evid_le ha ρ s ε hM)
  have h2 := (le_abs_self _).trans (abs_dot_incr_le (B := B) ha hρ s ε ω)
  push_cast
  linarith

theorem ch_zB_sub_le {a ρ M : ℝ} (ha : 0 ≤ a) (hρ : |ρ| ≤ 1) (s : ℝ≥0)
    {ω : Ω} (hM : ∀ i, |evid B A ρ s ω i| ≤ M) :
    |ch a (zB B A ρ s ω) - ch a (evid B A ρ s ω)| ≤
      Real.exp (a * (D * M)) * (a * (∑ i, |B i 1 ω - B i s ω|) *
        Real.exp (a * ∑ i, |B i 1 ω - B i s ω|)) := by
  set L := ∑ i, |B i 1 ω - B i s ω|
  have hL : 0 ≤ L := Finset.sum_nonneg fun i _ => abs_nonneg _
  rw [ch_eq, ch_eq, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_nonneg (by positivity)]
  have h1 : ∀ ε ∈ (Finset.univ : Finset (Fin D → Bool)),
      |Real.exp (∑ i, a * sg ε i * zB B A ρ s ω i) -
        Real.exp (∑ i, a * sg ε i * evid B A ρ s ω i)| ≤
      Real.exp (a * (D * M)) * (a * L * Real.exp (a * L)) := fun ε _ => by
    have h2 := (le_abs_self _).trans (abs_dot_evid_le ha ρ s ε hM)
    have h3 := abs_dot_incr_le (B := B) ha hρ s ε ω
    rw [dot_zB, Real.exp_add, ← mul_sub_one, abs_mul, abs_of_pos (Real.exp_pos _)]
    refine mul_le_mul (Real.exp_le_exp.2 h2) ((abs_exp_sub_one_le _).trans ?_) (abs_nonneg _)
      (Real.exp_pos _).le
    exact mul_le_mul h3 (Real.exp_le_exp.2 h3) (Real.exp_pos _).le (by positivity)
  calc _ ≤ (1 / 2 : ℝ) ^ D * ∑ ε : Fin D → Bool,
        Real.exp (a * (D * M)) * (a * L * Real.exp (a * L)) :=
        mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum h1))
          (by positivity)
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, card_signs, one_mul]

/-- The pointwise estimate behind `gain_upper`. -/
theorem gain_pointwise {a ρ M : ℝ} (ha : 0 ≤ a) (hρ : |ρ| ≤ 1) {s : ℝ≥0} (hs : s < 1)
    {R R₁ : ℝ} (hR : R ≤ R₁) {ω : Ω} (hM : ∀ i, |evid B A ρ s ω i| ≤ M) {f : ℝ} (h0 : 0 ≤ f)
    (h1 : f ≤ 1) :
    f * (ch a (evid B A ρ 1 ω) - ch a (evid B A ρ s ω)) ≤
      f * ((far B s R)ᶜ.indicator 1 ω * (ch a (zB B A ρ s ω) - ch a (evid B A ρ s ω))) +
      √(1 - (s : ℝ)) * (Real.exp (2 * (a * (D * M))) * Real.exp (2 * a * (D * R₁)) * f) +
      √(1 - (s : ℝ)) * ((Real.exp (a * (D * M)) * a + Real.exp (2 * (a * (D * M)))) *
        ((far B s R).indicator 1 ω * Real.exp ((2 * a + 1) * b1 B s ω))) +
      (1 / √(1 - (s : ℝ))) * ((1 / 2) ^ D * ∑ ε : Fin D → Bool,
        f * xA B A ρ s (fun i => a * sg ε i) ω ^ 2) := by
  set q := √(1 - (s : ℝ)) with hq
  have hsr : 0 < q := Real.sqrt_pos.2 (one_sub_pos hs)
  set L := ∑ i, |B i 1 ω - B i s ω| with hL
  have hL0 : 0 ≤ L := Finset.sum_nonneg fun i _ => abs_nonneg _
  have hb0 := b1_nonneg (B := B) s ω
  set β := b1 B s ω
  have hLb : L ≤ β := l1_le_b1 hs ω
  have hLe : L = q * β := l1_eq hs ω
  set E2 := Real.exp (2 * (a * (D * M))) with hE2
  set X := fun ε : Fin D → Bool => xA B A ρ s (fun i => a * sg ε i) ω
  -- the part made by `A`
  have hA : ch a (evid B A ρ 1 ω) - ch a (zB B A ρ s ω) ≤
      q * (E2 * Real.exp (2 * a * L)) + (1 / q) * ((1 / 2) ^ D * ∑ ε : Fin D → Bool, X ε ^ 2) := by
    rw [ch_eq, ch_eq, ← mul_sub, ← Finset.sum_sub_distrib]
    have h3 : ∀ ε ∈ (Finset.univ : Finset (Fin D → Bool)),
        Real.exp (∑ i, a * sg ε i * evid B A ρ 1 ω i) -
          Real.exp (∑ i, a * sg ε i * zB B A ρ s ω i) ≤
        q * (E2 * Real.exp (2 * a * L)) + (1 / q) * X ε ^ 2 := fun ε _ => by
      rw [exp_zB_eq ρ s]
      have h4 := exp_zB_sq_le ha hρ s ε hM
      set G := Real.exp (∑ i, a * sg ε i * zB B A ρ s ω i)
      have h5 : G * Real.exp (lin (Sum.elim B A) (dC 0 (fun i => √(1 - ρ ^ 2) * (a * sg ε i)) s) ω)
          - G = G * X ε := by simp only [X, xA]; ring
      rw [h5]
      have h6 : G * X ε ≤ q * G ^ 2 + (1 / q) * X ε ^ 2 := by
        have h7 : q * G ^ 2 + (1 / q) * X ε ^ 2 - G * X ε =
            (1 / q) * ((q * G - X ε / 2) ^ 2 + 3 / 4 * X ε ^ 2) := by field_simp; ring
        have h8 : 0 ≤ (1 / q) * ((q * G - X ε / 2) ^ 2 + 3 / 4 * X ε ^ 2) := by positivity
        linarith
      refine h6.trans (add_le_add_left (mul_le_mul_of_nonneg_left h4 hsr.le) _)
    calc _ ≤ (1 / 2 : ℝ) ^ D * ∑ ε : Fin D → Bool,
          (q * (E2 * Real.exp (2 * a * L)) + (1 / q) * X ε ^ 2) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum h3) (by positivity)
      _ = ((1 / 2 : ℝ) ^ D * ((Finset.univ : Finset (Fin D → Bool)).card : ℝ)) *
          (q * (E2 * Real.exp (2 * a * L))) +
          (1 / q) * ((1 / 2) ^ D * ∑ ε : Fin D → Bool, X ε ^ 2) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]; ring
      _ = _ := by rw [card_signs, one_mul]
  have hX0 : 0 ≤ (1 / q) * ((1 / 2) ^ D * ∑ ε : Fin D → Bool, X ε ^ 2) :=
    mul_nonneg (by positivity) (mul_nonneg (by positivity)
      (Finset.sum_nonneg fun ε _ => sq_nonneg _))
  have hsum : (1 / q) * ((1 / 2) ^ D * ∑ ε : Fin D → Bool, f * X ε ^ 2) =
      f * ((1 / q) * ((1 / 2) ^ D * ∑ ε : Fin D → Bool, X ε ^ 2)) := by
    rw [← Finset.mul_sum]; ring
  rw [hsum]
  have hE2p : 0 < E2 := Real.exp_pos _
  by_cases hf : ω ∈ far B s R
  · rw [Set.indicator_of_notMem (by simpa using hf), Set.indicator_of_mem hf]
    simp only [Pi.one_apply, zero_mul, mul_zero, zero_add, one_mul]
    have h4 := (le_abs_self _).trans (ch_zB_sub_le ha hρ s hM)
    have h5 : a * L * Real.exp (a * L) ≤ q * (a * Real.exp ((2 * a + 1) * β)) := by
      rw [hLe]
      have h6 : β * Real.exp (a * (q * β)) ≤ Real.exp ((2 * a + 1) * β) := by
        have h7 : β ≤ Real.exp β := by linarith [Real.add_one_le_exp β]
        calc _ ≤ Real.exp β * Real.exp (a * β) := by
              refine mul_le_mul h7 (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (Real.exp_pos _).le
              rw [← hLe]; exact mul_le_mul_of_nonneg_left hLb ha
          _ ≤ _ := by
              rw [← Real.exp_add, Real.exp_le_exp]; nlinarith [mul_nonneg ha hb0]
      calc _ = q * a * (β * Real.exp (a * (q * β))) := by ring
        _ ≤ q * a * Real.exp ((2 * a + 1) * β) :=
            mul_le_mul_of_nonneg_left h6 (by positivity)
        _ = _ := by ring
    have h8 : Real.exp (2 * a * L) ≤ Real.exp ((2 * a + 1) * β) :=
      Real.exp_le_exp.2 (by nlinarith [mul_le_mul_of_nonneg_left hLb ha])
    set T := Real.exp ((2 * a + 1) * β)
    have hT : 0 < T := Real.exp_pos _
    have h9 : ch a (evid B A ρ 1 ω) - ch a (evid B A ρ s ω) ≤
        q * ((Real.exp (a * (D * M)) * a + E2) * T) +
          (1 / q) * ((1 / 2) ^ D * ∑ ε : Fin D → Bool, X ε ^ 2) := by
      have h10 := mul_le_mul_of_nonneg_left h5 (Real.exp_pos (a * (D * M))).le
      have h11 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h8 hE2p.le) hsr.le
      calc _ = (ch a (evid B A ρ 1 ω) - ch a (zB B A ρ s ω)) +
            (ch a (zB B A ρ s ω) - ch a (evid B A ρ s ω)) := by ring
        _ ≤ _ := add_le_add (hA.trans (add_le_add_left h11 _)) (h4.trans h10)
        _ = _ := by ring
    have h12 : 0 ≤ q * ((Real.exp (a * (D * M)) * a + E2) * T) := by positivity
    have h13 : 0 ≤ q * (E2 * Real.exp (2 * a * (D * R₁)) * f) := by positivity
    calc _ ≤ f * (q * ((Real.exp (a * (D * M)) * a + E2) * T) +
          (1 / q) * ((1 / 2) ^ D * ∑ ε : Fin D → Bool, X ε ^ 2)) :=
          mul_le_mul_of_nonneg_left h9 h0
      _ = f * (q * ((Real.exp (a * (D * M)) * a + E2) * T)) +
          f * ((1 / q) * ((1 / 2) ^ D * ∑ ε : Fin D → Bool, X ε ^ 2)) := by ring
      _ ≤ _ := by
          have := mul_le_of_le_one_left h12 h1
          linarith
  · rw [Set.indicator_of_mem (by simpa using hf), Set.indicator_of_notMem hf]
    simp only [Pi.one_apply, zero_mul, mul_zero, one_mul, add_zero]
    have hn : nB B s ω ≤ R₁ := (not_lt.1 hf).trans hR
    have h3 : Real.exp (2 * a * L) ≤ Real.exp (2 * a * (D * R₁)) := by
      refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ((l1_le_nB s ω).trans ?_) (by positivity))
      exact mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg D)
    have h4 := hA.trans (add_le_add_left (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left h3 hE2p.le) hsr.le) _)
    calc _ = f * (ch a (zB B A ρ s ω) - ch a (evid B A ρ s ω)) +
          f * (ch a (evid B A ρ 1 ω) - ch a (zB B A ρ s ω)) := by ring
      _ ≤ _ := add_le_add_right (mul_le_mul_of_nonneg_left h4 h0) _
      _ = _ := by ring

end MartingalePowerUnknownTickSizesSynthesis
