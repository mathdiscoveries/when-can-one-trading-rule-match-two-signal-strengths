/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module


public import MartingalePowerUnknownTickSizesSynthesis.Gain

/-!
# Late times

The conditional means of a payoff converge to it in mean square as `s → 1`. `Moves.lean` bounds the
mean-square change of the weight after time `s` by a constant times `√(1 - s)`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace MartingalePowerUnknownTickSizesSynthesis

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

section General

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {ι : Type*} {W : ι → ℝ≥0 → Ω → ℝ}
  [Fintype ι] [DecidableEq ι]

/-- An elementary integral is close to variables that are decided slightly before time one. -/
theorem elemSpan_late (h : IsBrownianFamily W P) {S : Set ι} {I : Ω → ℝ} (hI : I ∈ elemSpan W S) :
    ∀ ε > 0, ∃ s₀ : ℝ≥0, s₀ < 1 ∧ ∀ s, s₀ ≤ s → s ≤ 1 →
      ∃ H, Measurable[past W s] H ∧ MemLp H 2 P ∧ nrm P (fun ω => I ω - H ω) < ε := by
  have : IsProbabilityMeasure P := h.independent.isProbabilityMeasure
  induction hI using Submodule.span_induction with
  | mem I hI =>
    obtain ⟨i, a, b, G, -, hab, hb, hG, ⟨C, hC⟩, rfl⟩ := hI
    intro ε hε
    have hG2 : ∀ s, a ≤ s → MemLp G 2 P := fun s _ =>
      memLp_of_abs_le (hG.mono (h.past_le _) le_rfl).aestronglyMeasurable hC
    rcases (hab.trans hb).eq_or_lt with ha | ha
    · refine ⟨0, zero_lt_one, fun s _ _ => ⟨fun _ => 0, measurable_const, MemLp.zero', ?_⟩⟩
      have hb' : b = a := le_antisymm (hb.trans ha.ge) hab
      simp only [hb', sub_self, mul_zero]
      simpa [nrm] using hε
    · -- cut the increment at the time `s`
      obtain ⟨δ, hδ0, hδ⟩ : ∃ δ : ℝ, 0 < δ ∧ nrm P G * √δ < ε := by
        refine ⟨(ε / (nrm P G + 1)) ^ 2, by have := nrm_nonneg (P := P) G; positivity, ?_⟩
        have h0 := nrm_nonneg (P := P) G
        rw [Real.sqrt_sq (by positivity)]
        calc nrm P G * (ε / (nrm P G + 1)) < (nrm P G + 1) * (ε / (nrm P G + 1)) := by
              have : 0 < ε / (nrm P G + 1) := by positivity
              nlinarith
          _ = ε := by field_simp
      refine ⟨max a (1 - ⟨δ, hδ0.le⟩), max_lt ha (tsub_lt_self one_pos hδ0), fun s hs hs1 => ?_⟩
      have has : a ≤ s := (le_max_left _ _).trans hs
      have hds : (1 : ℝ) - s ≤ δ := by
        have h1 : (1 : ℝ≥0) ≤ s + ⟨δ, hδ0.le⟩ := tsub_le_iff_right.1 ((le_max_right _ _).trans hs)
        have h2 : (1 : ℝ) ≤ s + δ := by exact_mod_cast h1
        linarith
      have hm : a ≤ min b s := le_min hab has
      refine ⟨fun ω => G ω * (W i (min b s) ω - W i a ω),
        (hG.mono (past_mono has) le_rfl).mul ((measurable_past i (min_le_right _ _)).sub
          (measurable_past i has)), (h.memLp_past_mul_inc hm hG (hG2 s has)).1, ?_⟩
      have e : (fun ω => G ω * (W i b ω - W i a ω) - G ω * (W i (min b s) ω - W i a ω)) =
          fun ω => G ω * (W i b ω - W i (min b s) ω) := by ext ω; ring
      have h1 := (h.memLp_past_mul_inc (i := i) (min_le_left b s)
        (hG.mono (past_mono hm) le_rfl) (hG2 s has)).2
      rw [e, nrm, h1, Real.sqrt_mul (integral_nonneg fun _ => sq_nonneg _)]
      refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (nrm_nonneg G)) hδ
      refine le_trans ?_ hds
      rcases le_total b s with h3 | h3
      · rw [min_eq_left h3, sub_self]
        have : (s : ℝ) ≤ 1 := by exact_mod_cast hs1
        linarith
      · rw [min_eq_right h3]
        have : (b : ℝ) ≤ 1 := by exact_mod_cast hb
        linarith
  | zero =>
    intro ε hε
    exact ⟨0, zero_lt_one, fun s _ _ => ⟨fun _ => 0, measurable_const, MemLp.zero', by
      simpa [nrm] using hε⟩⟩
  | add I J hI hJ ihI ihJ =>
    intro ε hε
    obtain ⟨s₁, h1, h1'⟩ := ihI (ε / 2) (by linarith)
    obtain ⟨s₂, h2, h2'⟩ := ihJ (ε / 2) (by linarith)
    refine ⟨max s₁ s₂, max_lt h1 h2, fun s hs hs1 => ?_⟩
    obtain ⟨H, m1, m2, m3⟩ := h1' s ((le_max_left _ _).trans hs) hs1
    obtain ⟨H', n1, n2, n3⟩ := h2' s ((le_max_right _ _).trans hs) hs1
    refine ⟨fun ω => H ω + H' ω, m1.add n1, m2.add n2, ?_⟩
    have h3 := nrm_add_le (P := P) ((h.memLp_elemSpan hI).sub m2) ((h.memLp_elemSpan hJ).sub n2)
    have e : (fun ω => (I + J) ω - (H ω + H' ω)) = fun ω => (I - H) ω + (J - H') ω := by
      ext ω; simp only [Pi.add_apply, Pi.sub_apply]; ring
    rw [e]
    calc _ ≤ _ := h3
      _ < ε / 2 + ε / 2 := add_lt_add m3 n3
      _ = ε := by ring
  | smul a I hI ih =>
    intro ε hε
    obtain ⟨s₁, h1, h1'⟩ := ih (ε / (|a| + 1)) (by positivity)
    refine ⟨s₁, h1, fun s hs hs1 => ?_⟩
    obtain ⟨H, m1, m2, m3⟩ := h1' s hs hs1
    refine ⟨fun ω => a * H ω, m1.const_mul a, m2.const_mul a, ?_⟩
    have e : (fun ω => (a • I) ω - a * H ω) = fun ω => a * (I ω - H ω) := by
      ext ω; simp only [Pi.smul_apply, smul_eq_mul]; ring
    rw [e, nrm_const_mul]
    have h0 := nrm_nonneg (P := P) (fun ω => I ω - H ω)
    calc |a| * nrm P (fun ω => I ω - H ω) ≤ (|a| + 1) * nrm P (fun ω => I ω - H ω) := by nlinarith
      _ < (|a| + 1) * (ε / (|a| + 1)) := by gcongr
      _ = ε := by field_simp

end General

variable {D : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {B A : Fin D → ℝ≥0 → Ω → ℝ}
  {α : ℝ} (h : IsBrownianFamily (Sum.elim B A) P)
include h

/-- The conditional mean is the best approximation from the past. -/
theorem nrm_sub_cm_le {F H : Ω → ℝ} (hF : IsBrownianPayoff P B A α F) {s : ℝ≥0}
    (hH : Measurable[past (Sum.elim B A) s] H) (hH2 : MemLp H 2 P) :
    nrm P (fun ω => F ω - cm P B A s F ω) ≤ nrm P (fun ω => F ω - H ω) := by
  have hF2 : MemLp F 2 P := hF.memLp h
  have hC2 : MemLp (cm P B A s F) 2 P := memLp_cm h hF s
  have i1 := (hF2.sub hC2).integrable_sq
  have hd : MemLp (fun ω => cm P B A s F ω - H ω) 2 P := hC2.sub hH2
  have i2 := integrable_mul' hd (hF2.sub hC2)
  have h1 : ∫ ω, (cm P B A s F ω - H ω) * (F ω - cm P B A s F ω) ∂P = 0 := by
    have := integral_mul_cm h hF2 (H := fun ω => cm P B A s F ω - H ω)
      ((measurable_cm s F).sub hH) hd
    have e : (fun ω => (cm P B A s F ω - H ω) * (F ω - cm P B A s F ω)) = fun ω =>
        (cm P B A s F ω - H ω) * F ω - (cm P B A s F ω - H ω) * cm P B A s F ω := by ext ω; ring
    rw [e, integral_sub (integrable_mul' hd hF2) (integrable_mul' hd hC2), this, sub_self]
  refine Real.sqrt_le_sqrt ?_
  have e : (fun ω => (F ω - H ω) ^ 2) = fun ω => ((F ω - cm P B A s F ω) ^ 2 +
      2 * ((cm P B A s F ω - H ω) * (F ω - cm P B A s F ω))) + (cm P B A s F ω - H ω) ^ 2 := by
    ext ω; ring
  have i1' : Integrable (fun ω => (F ω - cm P B A s F ω) ^ 2) P := i1
  have i2' : Integrable (fun ω => 2 * ((cm P B A s F ω - H ω) * (F ω - cm P B A s F ω))) P :=
    i2.const_mul 2
  have i3 : Integrable (fun ω => (F ω - cm P B A s F ω) ^ 2 +
      2 * ((cm P B A s F ω - H ω) * (F ω - cm P B A s F ω))) P := i1'.add i2'
  rw [e, integral_add i3 hd.integrable_sq, integral_add i1' i2', integral_const_mul, h1]
  have := integral_nonneg (μ := P) fun ω => sq_nonneg (cm P B A s F ω - H ω)
  linarith

/-- The conditional means converge to the payoff. -/
theorem cm_late {F : Ω → ℝ} (hF : IsBrownianPayoff P B A α F) : ∀ ε > 0, ∃ s₀ : ℝ≥0, s₀ < 1 ∧
    ∀ s, s₀ ≤ s → s ≤ 1 → nrm P (fun ω => F ω - cm P B A s F ω) < ε := by
  have : IsProbabilityMeasure P := h.independent.isProbabilityMeasure
  intro ε hε
  have hX := isIto_iff_B.1 hF.2
  obtain ⟨I, hI, h1⟩ := hX.2 (ε / 2) (by linarith)
  obtain ⟨s₀, h0, h2⟩ := elemSpan_late h hI (ε / 2) (by linarith)
  refine ⟨s₀, h0, fun s hs hs1 => ?_⟩
  obtain ⟨H, m1, m2, m3⟩ := h2 s hs hs1
  refine lt_of_le_of_lt (nrm_sub_cm_le h hF (H := fun ω => H ω + α) (m1.add_const α)
    (m2.add (memLp_const α))) ?_
  have e : (fun ω => F ω - (H ω + α)) =
      fun ω => (fun ω => F ω - α - I ω) ω + (fun ω => I ω - H ω) ω := by ext ω; simp only; ring
  rw [e]
  refine lt_of_le_of_lt (nrm_add_le (hX.1.sub (h.memLp_elemSpan hI))
    ((h.memLp_elemSpan hI).sub m2)) ?_
  linarith

end MartingalePowerUnknownTickSizesSynthesis
