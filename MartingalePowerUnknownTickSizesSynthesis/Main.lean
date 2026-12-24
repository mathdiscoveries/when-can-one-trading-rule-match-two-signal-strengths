/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module


public import MartingalePowerUnknownTickSizesSynthesis.Attain
public import MartingalePowerUnknownTickSizesSynthesis.Binary
public import MartingalePowerUnknownTickSizesSynthesis.Gap

/-!
# The memory threshold

This file proves `memory_threshold`, the second compared theorem. Through its imports it also gives
access to the modules that prove the other seven.
-/

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace MartingalePowerUnknownTickSizesSynthesis

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators Classical NNReal ENNReal

/-- With growing memory the smallest worst-case loss vanishes for both classes. -/
theorem grow_loss {R : Finset ℝ} {ms ns : ℕ → ℕ} {α : ℝ} (h : Reg ms ns) (hR : ∀ r ∈ R, 0 < r)
    (hcard : 2 ≤ R.card) (hα : 0 < α ∧ α < 1) {ν : {r // r ∈ R} → ℝ} (hν : FullLaw ν) {K : Set ℝ}
    (hK : IsCompact K) (hpos : ∀ u ∈ K, 0 < u) (hne : K.Nonempty) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in atTop, ∀ 𝒜 : Set (Rec R (ms i) (ns i) → ℝ), tradePayoffs R (ms i) (ns i) α ⊆ 𝒜 →
      𝒜 ⊆ randPayoffs R (ms i) (ns i) α → |minLoss 𝒜 α ν K - 0| ≤ ε := by
  obtain ⟨y, hy, hy2⟩ := grow_opt h hR hcard hα hν hK hpos (half_pos hε)
  filter_upwards [hy2 _ (unif_id K) (fun _ => ν) (fun _ => hν.isLaw) (fun r => tendsto_const_nhds),
    signal_small h.h_top hK] with i i1 i2 𝒜 h1 h2
  have a1 := min_nonneg hα.1.le hν.isLaw i2 h2
  have a2 := min_le hα.1.le hν.isLaw i2 h2 (h1 ⟨y i, (hy i).adm, rfl⟩)
  have a3 : worstLoss α ν K (tradePayoff α (y i)) ≤ ε := by
    refine worst_le hne fun u hu => ?_
    obtain ⟨b1, b2⟩ := i1 u hu
    have b3 : optPower (randPayoffs R (ms i) (ns i) α) (signal (ms i) (ns i) u) ν ≤
        gV α (ratio ν) u + ε / 2 :=
      csSup_le ((rand_nonempty hα.1.le).image _) (by rintro _ ⟨f, hf, rfl⟩; exact b2 f hf)
    change _ ≤ power (signal (ms i) (ns i) u) ν (tradePayoff α (y i)) at b1
    linarith
  rw [sub_zero, abs_of_nonneg a1]
  exact a2.trans a3

/-- A sequence of memories that does not tend to infinity takes one value infinitely often. -/
theorem exists_const_sub {m : ℕ → ℕ} (h : ¬ Tendsto m atTop atTop) :
    ∃ (m₀ : ℕ) (φ : ℕ → ℕ), StrictMono φ ∧ ∀ i, m (φ i) = m₀ := by
  rw [tendsto_atTop] at h
  push Not at h
  obtain ⟨b, hb⟩ := h
  have h1 : ∃ m₀ < b, ∃ᶠ i in atTop, m i = m₀ := by
    by_contra hc
    push Not at hc
    have h2 : ∀ᶠ i in atTop, ∀ j ∈ Set.Iio b, m i ≠ j :=
      ((Set.finite_Iio b).eventually_all (l := atTop) (p := fun j i => m i ≠ j)).2 fun j hj =>
        hc j hj
    exact hb (h2.mono fun i hi => by
      by_contra hlt
      exact hi (m i) (by simpa using hlt) rfl)
  obtain ⟨m₀, -, h2⟩ := h1
  obtain ⟨φ, hφ, h3⟩ := Filter.extraction_of_frequently_atTop h2
  exact ⟨m₀, φ, hφ, h3⟩

/-- **The memory threshold.** Let `K` be a compact set of strengths `u = θ² √h > 0` with at least
two points.

First part. Let the horizon `n` and `h = n (n - 1) / (2 · 2 ^ m)` tend to infinity along any
sequence with memories `m ≥ 1`, otherwise unrestricted. Then one trading rule can match the best
randomized decision at every strength in `K` with vanishing loss if and only if `m → ∞`. The same
holds with one randomized decision in place of one trading rule.

Second part. At each fixed memory `m ≥ 1`, as `n → ∞`, the smallest worst-case loss converges for
both classes to the Brownian quantity `brownianLoss`, and this limit is strictly positive. -/
theorem memory_threshold.{u} (R : Finset ℝ) (hR : ∀ r ∈ R, 0 < r) (hcard : 2 ≤ R.card)
    (α : ℝ) (hα : 0 < α ∧ α < 1) (ν : {r // r ∈ R} → ℝ) (hν : FullLaw ν)
    (K : Set ℝ) (hK : IsCompact K) (hpos : ∀ u ∈ K, 0 < u) (htwo : K.Nontrivial) :
    (∀ m n : ℕ → ℕ, (∀ i, 1 ≤ m i) → Tendsto n atTop atTop →
      Tendsto (fun i => pairs (m i) (n i)) atTop atTop →
      (Tendsto (fun i => minLoss (tradePayoffs R (m i) (n i) α) α ν K) atTop (𝓝 0) ↔
        Tendsto m atTop atTop) ∧
      (Tendsto (fun i => minLoss (randPayoffs R (m i) (n i) α) α ν K) atTop (𝓝 0) ↔
        Tendsto m atTop atTop)) ∧
    (∀ m : ℕ, 1 ≤ m → ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (B A : Fin (2 ^ m) → ℝ≥0 → Ω → ℝ), IsBrownianFamily (Sum.elim B A) P →
      0 < brownianLoss P B A (ratio ν) α K ∧
      Tendsto (fun n => minLoss (tradePayoffs R m n α) α ν K) atTop
        (𝓝 (brownianLoss P B A (ratio ν) α K)) ∧
      Tendsto (fun n => minLoss (randPayoffs R m n α) α ν K) atTop
        (𝓝 (brownianLoss P B A (ratio ν) α K))) := by
  have two : ∀ m : ℕ, 1 ≤ m → ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω)
      [IsProbabilityMeasure P] (B A : Fin (2 ^ m) → ℝ≥0 → Ω → ℝ), IsBrownianFamily (Sum.elim B A) P →
      0 < brownianLoss P B A (ratio ν) α K ∧
      Tendsto (fun n => minLoss (tradePayoffs R m n α) α ν K) atTop
        (𝓝 (brownianLoss P B A (ratio ν) α K)) ∧
      Tendsto (fun n => minLoss (randPayoffs R m n α) α ν K) atTop
        (𝓝 (brownianLoss P B A (ratio ν) α K)) := by
    intro m hm Ω _ P _ B A hW
    obtain ⟨-, -, h1, h2⟩ :=
      fixed_memory_loss R hR hcard α hα ν hν K hK hpos htwo.nonempty m hm Ω P B A hW
    have h3 := h2 (fun _ => id) (fun _ => measurable_id) (unif_id K)
    simp only [Set.image_id] at h3
    exact ⟨h1 htwo, h3⟩
  refine ⟨fun m n hm hn hh => ?_, two⟩
  have down : Tendsto m atTop atTop → ∀ ε > 0, ∀ᶠ i in atTop,
      ∀ 𝒜 : Set (Rec R (m i) (n i) → ℝ), tradePayoffs R (m i) (n i) α ⊆ 𝒜 →
        𝒜 ⊆ randPayoffs R (m i) (n i) α → |minLoss 𝒜 α ν K - 0| ≤ ε := fun hmt ε hε =>
    grow_loss ⟨hmt, hn, hh⟩ hR hcard hα hν hK hpos htwo.nonempty hε
  -- a memory that recurs keeps the loss away from zero
  have up : ∀ g : ℕ → ℕ → ℝ, (∀ m₀, 1 ≤ m₀ → ∃ c : ℝ, 0 < c ∧ Tendsto (g m₀) atTop (𝓝 c)) →
      Tendsto (fun i => g (m i) (n i)) atTop (𝓝 0) → Tendsto m atTop atTop := by
    intro g hg h0
    by_contra hc
    obtain ⟨m₀, φ, hφ, h1⟩ := exists_const_sub hc
    obtain ⟨c, hc0, h2⟩ := hg m₀ (h1 0 ▸ hm (φ 0))
    have h3 := h0.comp hφ.tendsto_atTop
    have h4 := h2.comp (hn.comp hφ.tendsto_atTop)
    have h5 : (fun i => g (m i) (n i)) ∘ φ = g m₀ ∘ (n ∘ φ) := by
      funext i
      simp only [Function.comp, h1]
    rw [h5] at h3
    exact hc0.ne (tendsto_nhds_unique h3 h4)
  refine ⟨⟨up (fun m n => minLoss (tradePayoffs R m n α) α ν K) fun m₀ h0 => ?_, fun hmt => ?_⟩,
    ⟨up (fun m n => minLoss (randPayoffs R m n α) α ν K) fun m₀ h0 => ?_, fun hmt => ?_⟩⟩
  · obtain ⟨Ω, mΩ, P, _, B, A, hW⟩ := exists_brownianPair.{u} (2 ^ m₀)
    obtain ⟨h1, h2, -⟩ := two m₀ h0 Ω P B A hW
    exact ⟨_, h1, h2⟩
  · simp only [Metric.tendsto_nhds, Real.dist_eq]
    intro ε hε
    filter_upwards [down hmt (ε / 2) (half_pos hε)] with i hi
    exact (hi _ subset_rfl (trade_sub_rand R _ _ α)).trans_lt (half_lt_self hε)
  · obtain ⟨Ω, mΩ, P, _, B, A, hW⟩ := exists_brownianPair.{u} (2 ^ m₀)
    obtain ⟨h1, -, h2⟩ := two m₀ h0 Ω P B A hW
    exact ⟨_, h1, h2⟩
  · simp only [Metric.tendsto_nhds, Real.dist_eq]
    intro ε hε
    filter_upwards [down hmt (ε / 2) (half_pos hε)] with i hi
    exact (hi _ (trade_sub_rand R _ _ α) subset_rfl).trans_lt (half_lt_self hε)

end MartingalePowerUnknownTickSizesSynthesis
