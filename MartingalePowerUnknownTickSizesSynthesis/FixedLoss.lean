/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module


public import MartingalePowerUnknownTickSizesSynthesis.Average
public import MartingalePowerUnknownTickSizesSynthesis.Gap

/-!
# The smallest worst-case loss at fixed memory
-/

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace MartingalePowerUnknownTickSizesSynthesis

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators Classical NNReal ENNReal

section Finite

variable {R : Finset ℝ} {m n : ℕ} {ν : {r // r ∈ R} → ℝ} {α : ℝ}

theorem rand_nonempty (hα : 0 ≤ α) : (randPayoffs R m n α).Nonempty :=
  (trade_nonempty hα).mono (trade_sub_rand R m n α)

theorem loss_unit (hα : 0 ≤ α) (hν : IsLaw ν) {θ : ℝ} (h : |θ| < 1) {f : Rec R m n → ℝ}
    (hf : f ∈ randPayoffs R m n α) : 0 ≤ optPower (randPayoffs R m n α) θ ν - power θ ν f ∧
      optPower (randPayoffs R m n α) θ ν - power θ ν f ≤ 1 := by
  obtain ⟨h1, h2, h3⟩ := opt_unit hα hν h (subset_rfl (a := randPayoffs R m n α)) (rand_nonempty hα)
  have := h1 f hf
  have := (power_unit hν h hf.1).1
  constructor <;> linarith

theorem le_worst (hα : 0 ≤ α) (hν : IsLaw ν) {K : Set ℝ} (hK : ∀ u ∈ K, |signal m n u| < 1)
    {f : Rec R m n → ℝ} (hf : f ∈ randPayoffs R m n α) {u : ℝ} (hu : u ∈ K) :
    optPower (randPayoffs R m n α) (signal m n u) ν - power (signal m n u) ν f ≤
      worstLoss α ν K f := by
  refine le_ciSup (f := fun u : K =>
    optPower (randPayoffs R m n α) (signal m n u) ν - power (signal m n u) ν f) ?_ ⟨u, hu⟩
  exact ⟨1, by rintro _ ⟨v, rfl⟩; exact (loss_unit hα hν (hK v v.2) hf).2⟩

theorem worst_le {K : Set ℝ} (hne : K.Nonempty) {f : Rec R m n → ℝ} {c : ℝ} (h : ∀ u ∈ K,
    optPower (randPayoffs R m n α) (signal m n u) ν - power (signal m n u) ν f ≤ c) :
    worstLoss α ν K f ≤ c := by
  have := hne.to_subtype
  exact ciSup_le fun u => h u u.2

theorem worst_nonneg (hα : 0 ≤ α) (hν : IsLaw ν) {K : Set ℝ} (hK : ∀ u ∈ K, |signal m n u| < 1)
    {f : Rec R m n → ℝ} (hf : f ∈ randPayoffs R m n α) : 0 ≤ worstLoss α ν K f :=
  Real.iSup_nonneg fun u => (loss_unit hα hν (hK u u.2) hf).1

theorem min_nonneg (hα : 0 ≤ α) (hν : IsLaw ν) {K : Set ℝ} (hK : ∀ u ∈ K, |signal m n u| < 1)
    {𝒜 : Set (Rec R m n → ℝ)} (h𝒜 : 𝒜 ⊆ randPayoffs R m n α) : 0 ≤ minLoss 𝒜 α ν K :=
  Real.sInf_nonneg (by rintro _ ⟨f, hf, rfl⟩; exact worst_nonneg hα hν hK (h𝒜 hf))

theorem min_le (hα : 0 ≤ α) (hν : IsLaw ν) {K : Set ℝ} (hK : ∀ u ∈ K, |signal m n u| < 1)
    {𝒜 : Set (Rec R m n → ℝ)} (h𝒜 : 𝒜 ⊆ randPayoffs R m n α) {f : Rec R m n → ℝ} (hf : f ∈ 𝒜) :
    minLoss 𝒜 α ν K ≤ worstLoss α ν K f :=
  csInf_le ⟨0, by rintro _ ⟨g, hg, rfl⟩; exact worst_nonneg hα hν hK (h𝒜 hg)⟩ ⟨f, hf, rfl⟩

theorem le_min {K : Set ℝ} {𝒜 : Set (Rec R m n → ℝ)} (hne : 𝒜.Nonempty) {c : ℝ}
    (h : ∀ f ∈ 𝒜, c ≤ worstLoss α ν K f) : c ≤ minLoss 𝒜 α ν K :=
  le_csInf (hne.image _) (by rintro _ ⟨f, hf, rfl⟩; exact h f hf)

end Finite

section Limit

variable {D : ℕ} {R : Finset ℝ} {G : Grid D} {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  {B A : Fin D → ℝ≥0 → Ω → ℝ}

/-- The best power at each strength converges to the Brownian value, uniformly. -/
theorem opt_close (H : Approx R G lik) (hR : ∀ r ∈ R, 0 < r) (hcard : 2 ≤ R.card) {α : ℝ}
    (hα : 0 ≤ α ∧ α ≤ 1) {ν : {r // r ∈ R} → ℝ} (hν : FullLaw ν)
    (h : IsBrownianFamily (Sum.elim B A) P) {K : Set ℝ} (hK : IsCompact K) (hpos : ∀ u ∈ K, 0 < u)
    {s : ℕ → ℝ → ℝ} (hsm : ∀ n, Measurable (s n)) (hs : TendstoUniformlyOn s id atTop K)
    {νs : ℕ → {r // r ∈ R} → ℝ} (hlaw : ∀ i, IsLaw (νs i))
    (hlim : ∀ r, Tendsto (fun i => νs i r) atTop (𝓝 (ν r))) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in atTop, ∀ u ∈ K,
      |optPower (randPayoffs R (G.m i) (G.n i) α) (signal (G.m i) (G.n i) (s i u)) (νs i) -
        brownianValue P B A (ratio ν) α (Measure.dirac u)| ≤ ε := by
  filter_upwards [avg_limit H hR hcard hα hν h hK hpos hsm hs hlaw hlim hε] with i hi u hu
  obtain ⟨h1, f, hf, h2⟩ := hi _ (isStrengthLaw_dirac hu hK.measurableSet)
  have e : ∀ g : Rec R (G.m i) (G.n i) → ℝ, avgPower (νs i) ((Measure.dirac u).map (s i)) g =
      power (signal (G.m i) (G.n i) (s i u)) (νs i) g := fun g => by
    rw [avg_map _ _ (hsm i), integral_dirac]
  rw [e] at h2
  exact sSup_close (fun g hg => by rw [← e]; exact h1 g hg) ⟨f, trade_sub_rand R _ _ α hf, h2⟩

/-- Every randomized decision loses at least the Brownian loss, in the limit. -/
theorem loss_lower (H : Approx R G lik) (hR : ∀ r ∈ R, 0 < r) (hcard : 2 ≤ R.card) {α : ℝ}
    (hα : 0 ≤ α ∧ α ≤ 1) {ν : {r // r ∈ R} → ℝ} (hν : FullLaw ν)
    (h : IsBrownianFamily (Sum.elim B A) P) {K : Set ℝ} (hK : IsCompact K) (hpos : ∀ u ∈ K, 0 < u)
    (hne : K.Nonempty)
    {s : ℕ → ℝ → ℝ} (hsm : ∀ n, Measurable (s n)) (hs : TendstoUniformlyOn s id atTop K)
    {νs : ℕ → {r // r ∈ R} → ℝ} (hlaw : ∀ i, IsLaw (νs i))
    (hlim : ∀ r, Tendsto (fun i => νs i r) atTop (𝓝 (ν r))) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in atTop, ∀ f ∈ randPayoffs R (G.m i) (G.n i) α,
      brownianLoss P B A (ratio ν) α K - ε ≤ worstLoss α (νs i) (s i '' K) f := by
  obtain ⟨π, hπ, hgap⟩ := exists_max_gap h hα hK (ratio ν) hne
  have hP := hπ.1
  filter_upwards [opt_close H hR hcard hα hν h hK hpos hsm hs hlaw hlim (half_pos hε),
    avg_up H hR hcard hα hν h hK hpos hsm hs hlaw hlim (half_pos hε),
    H.moved hR hcard hK hpos hs one_pos] with i i1 i2 i3 f hf
  have hsK : ∀ v ∈ s i '' K, |signal (G.m i) (G.n i) v| < 1 := by
    rintro _ ⟨u, hu, rfl⟩; exact (i3 (νs i) (hlaw i) u hu).1
  set w := worstLoss α (νs i) (s i '' K) f with hw
  have j2 : ∀ u ∈ K, |power (signal (G.m i) (G.n i) (s i u)) (νs i) f| ≤ 1 := fun u hu => by
    have := power_unit (hlaw i) (i3 (νs i) (hlaw i) u hu).1 hf.1
    rw [abs_of_nonneg this.1]; exact this.2
  have j3 : Integrable (fun u => power (signal (G.m i) (G.n i) (s i u)) (νs i) f) π :=
    law_integrable hπ ((continuous_power (νs i) f).measurable.comp (hsm i)) j2
  have j4 : ∫ u, brownianValue P B A (ratio ν) α (Measure.dirac u) ∂π ≤
      ∫ u, (power (signal (G.m i) (G.n i) (s i u)) (νs i) f + (w + ε / 2)) ∂π := by
    refine law_mono hπ (integrable_value h hα hK _ hπ) (j3.add (integrable_const _)) fun u hu => ?_
    have a1 := le_worst hα.1 (hlaw i) hsK hf (Set.mem_image_of_mem (s i) hu)
    have a2 := (abs_le.1 (i1 u hu)).1
    linarith
  rw [integral_add j3 (integrable_const _), law_const hπ] at j4
  have j5 := i2 π hπ f hf
  rw [avg_map _ _ (hsm i)] at j5
  unfold adaptationGap at hgap
  linarith

/-- For each `ε > 0` there is one family of trading rules whose worst loss is eventually at most the
Brownian loss plus `ε`. -/
theorem loss_upper (H : Approx R G lik) (hR : ∀ r ∈ R, 0 < r) (hcard : 2 ≤ R.card) {α : ℝ}
    (hα : 0 ≤ α ∧ α ≤ 1) {ν : {r // r ∈ R} → ℝ} (hν : FullLaw ν)
    (h : IsBrownianFamily (Sum.elim B A) P) {K : Set ℝ} (hK : IsCompact K) (hpos : ∀ u ∈ K, 0 < u)
    (hne : K.Nonempty) {ε : ℝ} (hε : 0 < ε) :
    ∃ y : (i : ℕ) → Fin (G.n i) → Rec R (G.m i) (G.n i) → ℝ, (∀ i, Good α (G.k₀ i) (y i)) ∧
      ∀ s : ℕ → ℝ → ℝ, (∀ n, Measurable (s n)) → TendstoUniformlyOn s id atTop K →
      ∀ νs : ℕ → {r // r ∈ R} → ℝ, (∀ i, IsLaw (νs i)) →
        (∀ r, Tendsto (fun i => νs i r) atTop (𝓝 (ν r))) → ∀ᶠ i in atTop,
          worstLoss α (νs i) (s i '' K) (tradePayoff α (y i)) ≤
            brownianLoss P B A (ratio ν) α K + ε := by
  obtain ⟨F, hF, hF2⟩ := exists_loss_payoff h hα hK (ratio ν)
  obtain ⟨y, hy, hy2⟩ := H.down hR hcard hα hν h hK hpos hF (half_pos hε)
  refine ⟨y, hy, fun s hsm hs νs hlaw hlim => ?_⟩
  filter_upwards [hy2 s hs νs hlaw hlim,
    opt_close H hR hcard hα hν h hK hpos hsm hs hlaw hlim (half_pos hε)] with i i1 i2
  refine worst_le (hne.image _) ?_
  rintro _ ⟨u, hu, rfl⟩
  have a1 := i1 u hu
  have a2 := (abs_le.1 (i2 u hu)).2
  have a3 := hF2 u hu
  linarith

/-- The smallest worst-case loss of either class converges to the Brownian loss. -/
theorem min_close (H : Approx R G lik) (hR : ∀ r ∈ R, 0 < r) (hcard : 2 ≤ R.card) {α : ℝ}
    (hα : 0 ≤ α ∧ α ≤ 1) {ν : {r // r ∈ R} → ℝ} (hν : FullLaw ν)
    (h : IsBrownianFamily (Sum.elim B A) P) {K : Set ℝ} (hK : IsCompact K) (hpos : ∀ u ∈ K, 0 < u)
    (hne : K.Nonempty)
    {s : ℕ → ℝ → ℝ} (hsm : ∀ n, Measurable (s n)) (hs : TendstoUniformlyOn s id atTop K)
    {νs : ℕ → {r // r ∈ R} → ℝ} (hlaw : ∀ i, IsLaw (νs i))
    (hlim : ∀ r, Tendsto (fun i => νs i r) atTop (𝓝 (ν r))) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in atTop, ∀ 𝒜 : Set (Rec R (G.m i) (G.n i) → ℝ), tradePayoffs R (G.m i) (G.n i) α ⊆ 𝒜 →
      𝒜 ⊆ randPayoffs R (G.m i) (G.n i) α →
      |minLoss 𝒜 α (νs i) (s i '' K) - brownianLoss P B A (ratio ν) α K| ≤ ε := by
  obtain ⟨y, hy, hy2⟩ := loss_upper H hR hcard hα hν h hK hpos hne hε
  filter_upwards [hy2 s hsm hs νs hlaw hlim,
    loss_lower H hR hcard hα hν h hK hpos hne hsm hs hlaw hlim hε,
    H.moved hR hcard hK hpos hs one_pos] with i i1 i2 i3 𝒜 h1 h2
  have hsK : ∀ v ∈ s i '' K, |signal (G.m i) (G.n i) v| < 1 := by
    rintro _ ⟨u, hu, rfl⟩; exact (i3 (νs i) (hlaw i) u hu).1
  have a1 := min_le hα.1 (hlaw i) hsK h2 (h1 ⟨y i, (hy i).adm, rfl⟩)
  have a2 := le_min ((trade_nonempty hα.1).mono h1) fun f hf => i2 f (h2 hf)
  rw [abs_le]
  constructor <;> linarith

end Limit

/-- **Exact loss at fixed memory.** Fix `m ≥ 1` and a nonempty compact set `K` of positive
strengths. The largest adaptation gap `Δ(K)` is attained by some Borel probability on `K`. It is
zero if `K` is a single point and strictly positive if `K` has two points. As `n → ∞`, the smallest
worst-case loss converges to `Δ(K)` for both classes. The limits also hold when each strength `u ∈
K` is replaced by `s n u`, for Borel maps `s n` converging to the identity uniformly on `K`. The
choice `s n = id` gives the unperturbed statement. -/
theorem fixed_memory_loss.{u} (R : Finset ℝ) (hR : ∀ r ∈ R, 0 < r) (hcard : 2 ≤ R.card)
    (α : ℝ) (hα : 0 < α ∧ α < 1) (ν : {r // r ∈ R} → ℝ) (hν : FullLaw ν)
    (K : Set ℝ) (hK : IsCompact K) (hpos : ∀ u ∈ K, 0 < u) (hne : K.Nonempty)
    (m : ℕ) (hm : 1 ≤ m)
    (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (B A : Fin (2 ^ m) → ℝ≥0 → Ω → ℝ) (hW : IsBrownianFamily (Sum.elim B A) P) :
    (∃ π, IsStrengthLaw K π ∧
      adaptationGap P B A (ratio ν) α π = brownianLoss P B A (ratio ν) α K) ∧
    (K.Subsingleton → brownianLoss P B A (ratio ν) α K = 0) ∧
    (K.Nontrivial → 0 < brownianLoss P B A (ratio ν) α K) ∧
    ∀ s : ℕ → ℝ → ℝ, (∀ n, Measurable (s n)) → TendstoUniformlyOn s id atTop K →
      Tendsto (fun n => minLoss (tradePayoffs R m n α) α ν (s n '' K)) atTop
        (𝓝 (brownianLoss P B A (ratio ν) α K)) ∧
      Tendsto (fun n => minLoss (randPayoffs R m n α) α ν (s n '' K)) atTop
        (𝓝 (brownianLoss P B A (ratio ν) α K)) := by
  have hα' : 0 ≤ α ∧ α ≤ 1 := ⟨hα.1.le, hα.2.le⟩
  refine ⟨exists_max_gap hW hα' hK _ hne, loss_subsingleton hW hα' hK _ hne, fun htwo =>
    brownianLoss_pos (ratio_mem_Ioo R hR hcard ν hν) hα hm hK hpos htwo hW, fun s hsm hs => ?_⟩
  have key := fun ε (hε : 0 < ε) => min_close (fixed_approx m R) hR hcard hα' hν hW hK hpos hne hsm hs
    (νs := fun _ => ν) (fun _ => hν.isLaw) (fun r => tendsto_const_nhds) (half_pos hε)
  simp only [Metric.tendsto_nhds, Real.dist_eq]
  refine ⟨fun ε hε => ?_, fun ε hε => ?_⟩
  · filter_upwards [key ε hε] with i hi
    exact (hi _ subset_rfl (trade_sub_rand R _ _ α)).trans_lt (half_lt_self hε)
  · filter_upwards [key ε hε] with i hi
    exact (hi _ (trade_sub_rand R _ _ α) subset_rfl).trans_lt (half_lt_self hε)

end MartingalePowerUnknownTickSizesSynthesis
