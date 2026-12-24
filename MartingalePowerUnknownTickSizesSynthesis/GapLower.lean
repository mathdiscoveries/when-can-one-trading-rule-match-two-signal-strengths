/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module


public import MartingalePowerUnknownTickSizesSynthesis.GapLow
public import Mathlib.Analysis.Convex.Slope

/-!
# The gain of an optimal payoff with a small conditional mean, from below
-/

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace MartingalePowerUnknownTickSizesSynthesis

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

theorem eq1_mono : Monotone eq1 := by
  have h0 : ∀ t : ℝ, t ≠ 0 → eq1 t = (Real.exp t - 1) / t := fun t ht => by
    rw [eq_div_iff ht, mul_comm]; exact mul_eq1 t
  intro x y hxy
  rcases eq_or_ne x 0 with rfl | hx
  · rcases eq_or_ne y 0 with rfl | hy
    · exact le_rfl
    · have hy' : 0 < y := lt_of_le_of_ne hxy (Ne.symm hy)
      rw [eq1_zero, h0 y hy, le_div_iff₀ hy']
      linarith [Real.add_one_le_exp y]
  · rcases eq_or_ne y 0 with rfl | hy
    · have hx' : x < 0 := lt_of_le_of_ne hxy hx
      rw [eq1_zero, h0 x hx, div_le_one_of_neg hx']
      linarith [Real.add_one_le_exp x]
    · rw [h0 x hx, h0 y hy]
      have := convexOn_exp.secant_mono (a := 0) (x := x) (y := y) (Set.mem_univ _) (Set.mem_univ _)
        (Set.mem_univ _) hx hy hxy
      simpa using this

variable {D : ℕ}

theorem gA_mono (ρ a : ℝ) (z x : Fin D → ℝ) {t τ : ℝ} (h : t ≤ τ) :
    gA ρ a z t x ≤ gA ρ a z τ x := by
  unfold gA
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ε _ =>
    mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le) (by positivity)
  set q := ∑ i, a * ρ * sg ε i * x i
  rcases le_total 0 q with hq | hq
  · exact mul_le_mul_of_nonneg_left (eq1_mono (mul_le_mul_of_nonneg_right h hq)) hq
  · exact mul_le_mul_of_nonpos_left (eq1_mono (mul_le_mul_of_nonpos_right h hq)) hq

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {B A : Fin D → ℝ≥0 → Ω → ℝ}
  {α : ℝ} (h : IsBrownianFamily (Sum.elim B A) P)
include h

/-- The lower bound for the gain of an optimal payoff on an event where its conditional mean is
between `exp(-Y² / 2)` and twice that number. -/
theorem gain_lower {ρ a : ℝ} {F : Ω → ℝ} (hF : IsBrownianPayoff P B A α F)
    (hopt : ∀ F', IsBrownianPayoff P B A α F' →
      ∫ ω, F' ω * ch a (evid B A ρ 1 ω) ∂P ≤ ∫ ω, F ω * ch a (evid B A ρ 1 ω) ∂P)
    {s : ℝ≥0} (hs : s < 1) {e : Fin D → ℝ} (he : ∑ i, e i ^ 2 = 1) {E : Set Ω}
    (hE : MeasurableSet[past (Sum.elim B A) s] E) {Y : ℝ} (hY : 4 < Y)
    (hC : ∀ ω ∈ E, Real.exp (-Y ^ 2 / 2) ≤ cm P B A s F ω ∧
      cm P B A s F ω ≤ 2 * Real.exp (-Y ^ 2 / 2)) {g₀ : ℝ} (hg₀ : 0 ≤ g₀)
    (hg : ∀ ω ∈ E, g₀ ≤ gA ρ a (evid B A ρ s ω) (√(1 - (s : ℝ)) * (Y - 4)) e) :
    √(1 - (s : ℝ)) * (Y - 4) * g₀ * ∫ ω, E.indicator 1 ω * F ω ∂P ≤
      ∫ ω, E.indicator 1 ω * F ω * (ch a (evid B A ρ 1 ω) - ch a (evid B A ρ s ω)) ∂P := by
  have : IsProbabilityMeasure P := h.independent.isProbabilityMeasure
  have hsr : 0 < √(1 - (s : ℝ)) := Real.sqrt_pos.2 (one_sub_pos hs)
  have c2 : ∀ t : ℝ≥0, MemLp (fun ω => ch a (evid B A ρ t ω)) 2 P := fun t =>
    memLp_ch_evid h ρ t a ENNReal.ofNat_ne_top
  have hF2 : MemLp F 2 P := hF.memLp h
  set V := Yt P B A s F e with hV
  have hV2 : MemLp V 2 P := memLp_Yt h e
  have mz : Measurable[past (Sum.elim B A) s] (evid B A ρ s) :=
    measurable_past_evid (B := B) (A := A) (t := s) (s := s) ρ le_rfl
  have mch : Measurable (ch a : (Fin D → ℝ) → ℝ) :=
    (continuous_ch.comp (Continuous.prodMk_right a)).measurable
  have h1 := (threshold_gain h ρ a F hs.le he hE).trans (optimal_gain h (c2 1) hopt hF hs he hE)
  rw [sub_self, zero_add] at h1
  -- the starting values agree
  have e1 : ∫ ω, E.indicator 1 ω * F ω * ch a (evid B A ρ s ω) ∂P =
      ∫ ω, E.indicator 1 ω * V ω * ch a (evid B A ρ s ω) ∂P := by
    have h2 := integral_Yt h hF hs he (H := fun ω => E.indicator 1 ω * ch a (evid B A ρ s ω))
      ((measurable_ind h hE).mul (mch.comp mz)) (memLp_ind_mul h hE (c2 s))
    calc _ = ∫ ω, E.indicator 1 ω * ch a (evid B A ρ s ω) * F ω ∂P :=
          integral_congr_ae (Eventually.of_forall fun ω => by ring)
      _ = _ := h2.symm
      _ = _ := integral_congr_ae (Eventually.of_forall fun ω => by simp only [hV]; ring)
  have e2 : ∫ ω, E.indicator 1 ω * V ω ∂P = ∫ ω, E.indicator 1 ω * F ω ∂P :=
    integral_Yt h hF hs he (measurable_ind h hE) (by
      simpa using memLp_ind_mul h hE (memLp_const (1 : ℝ)))
  have j1 := memLp_ind_mul h hE hF2
  have j2 := memLp_ind_mul h hE hV2
  have k1 := integrable_mul' j2 (memLp_ch_zdir h ρ s e a (p := 2) ENNReal.ofNat_ne_top)
  have k2 := integrable_mul' j2 (c2 s)
  have hsplit : ∫ ω, E.indicator 1 ω * F ω *
      (ch a (evid B A ρ 1 ω) - ch a (evid B A ρ s ω)) ∂P =
      ∫ ω, E.indicator 1 ω * F ω * ch a (evid B A ρ 1 ω) ∂P -
        ∫ ω, E.indicator 1 ω * F ω * ch a (evid B A ρ s ω) ∂P := by
    rw [← integral_sub (integrable_mul' j1 (c2 1)) (integrable_mul' j1 (c2 s))]
    exact integral_congr_ae (Eventually.of_forall fun ω => by ring)
  rw [hsplit, e1, ← e2, ← integral_const_mul]
  refine le_trans ?_ (sub_le_sub_right h1 _)
  rw [← integral_sub k1 k2]
  refine integral_mono ((j2.integrable (by norm_num)).const_mul _) (k1.sub k2) fun ω => ?_
  by_cases hω : ω ∈ E
  · simp only [Set.indicator_of_mem hω, Pi.one_apply, one_mul]
    obtain ⟨c1, c3⟩ := hC ω hω
    have hx0 : 0 ≤ Y - 4 := by linarith
    have c4 : 2 * Real.exp (-Y ^ 2 / 2) < 1 - Phi (Y - 4) := by
      refine lt_of_lt_of_le ?_ (tail_ge hx0)
      rw [lt_div_iff₀ (by norm_num)]
      have h3 : (7 : ℝ) < Real.exp ((Y ^ 2 - (Y - 4 + 1) ^ 2) / 2) := by
        have h4 := Real.add_one_le_exp ((Y ^ 2 - (Y - 4 + 1) ^ 2) / 2)
        nlinarith
      have h5 : Real.exp (-(Y - 4 + 1) ^ 2 / 2) =
          Real.exp (-Y ^ 2 / 2) * Real.exp ((Y ^ 2 - (Y - 4 + 1) ^ 2) / 2) := by
        rw [← Real.exp_add]; ring_nf
      rw [h5]
      have := Real.exp_pos (-Y ^ 2 / 2)
      nlinarith
    have c0 : 0 < cm P B A s F ω := lt_of_lt_of_le (Real.exp_pos _) c1
    have c5 : cm P B A s F ω < 1 := by
      have := Phi_pos (Y - 4); linarith
    rw [hV, Yt, thr_eq c0 c5]
    split_ifs with h7
    · simp only [mul_one, one_mul]
      have h8 := (cut_lt_iff c0 c5 (Y - 4)).2 (by linarith)
      have h9 : √(1 - (s : ℝ)) * (Y - 4) ≤ dB B A s e ω := by
        have := h8.trans h7
        rw [lt_div_iff₀ hsr] at this
        linarith
      set t := √(1 - (s : ℝ)) * (Y - 4) with ht
      have ht0 : 0 ≤ t := mul_nonneg hsr.le hx0
      have h10 : ch a (zdir B A ρ s e ω) - ch a (evid B A ρ s ω) =
          dB B A s e ω * gA ρ a (evid B A ρ s ω) (dB B A s e ω) e := by
        rw [mul_gA]; rfl
      rw [h10]
      exact mul_le_mul h9 ((hg ω hω).trans (gA_mono ρ a _ e h9)) hg₀ (ht0.trans h9)
    · simp
  · simp only [Set.indicator_of_notMem hω, zero_mul, mul_zero, sub_self, le_refl]

end MartingalePowerUnknownTickSizesSynthesis
