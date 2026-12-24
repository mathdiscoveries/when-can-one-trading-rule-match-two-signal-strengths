/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module


public import MartingalePowerUnknownTickSizesSynthesis.LawNet

/-!
# The best average power at fixed memory
-/

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace MartingalePowerUnknownTickSizesSynthesis

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators Classical NNReal ENNReal

theorem continuous_likMix {D : ℕ} {K : Set ℝ} (hK : IsCompact K) {π : Measure ℝ}
    (hπ : IsStrengthLaw K π) : Continuous (likMix (D := D) π) := by
  have := hπ.1
  have h1 : π.restrict K = π := Measure.restrict_eq_self_of_ae_mem (ae_mem_of_strengthLaw hπ)
  have h2 := continuous_parametric_integral_of_continuous (μ := π)
    (f := fun (z : Fin D → ℝ) (u : ℝ) => lik u z)
    (continuous_lik.comp (continuous_snd.prodMk continuous_fst)) hK
  rw [h1] at h2
  exact h2

theorem likMix_wgt {D : ℕ} {K : Set ℝ} (hK : IsCompact K) {π : Measure ℝ}
    (hπ : IsStrengthLaw K π) (L : Set ℝ) : Wgt L fun _ z => likMix (D := D) π z where
  cont := (continuous_likMix hK hπ).comp continuous_snd
  nonneg _ z := likMix_nonneg π z
  growth := by
    have := hπ.1
    obtain ⟨C, M, hC, hM, hb⟩ := (lik_wgt (D := D) hK).growth
    refine ⟨C, M, hC, hM, fun _ _ z => ?_⟩
    rw [abs_of_nonneg (likMix_nonneg π z), ← law_const hπ (C * Real.exp (M * ∑ j, |z j|))]
    have hm : Measurable fun u : ℝ => lik u z :=
      (continuous_lik.comp (continuous_id.prodMk continuous_const)).measurable
    exact law_mono hπ (law_integrable hπ hm fun u hu => hb u hu z) (integrable_const _)
      fun u hu => (le_abs_self _).trans (hb u hu z)

section Brownian

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {D : ℕ} {B A : Fin D → ℝ≥0 → Ω → ℝ}

theorem lik_equi (h : IsBrownianFamily (Sum.elim B A) P) (ρ : ℝ) {K : Set ℝ} (hK : IsCompact K)
    {η : ℝ} (hη : 0 < η) : ∃ δ > 0, ∀ u ∈ K, ∀ v ∈ K, |u - v| ≤ δ →
      ∫ ω, |lik u (evid B A ρ 1 ω) - lik v (evid B A ρ 1 ω)| ∂P ≤ η := by
  have h1 : ∀ w : ℝ, ∃ r > 0, ∀ u, dist u w < r →
      ∫ ω, |lik u (evid B A ρ 1 ω) - lik w (evid B A ρ 1 ω)| ∂P < η / 2 := fun w => by
    have h2 := (tendsto_lik_sub h ρ 1 w).eventually_lt_const (half_pos hη)
    obtain ⟨r, hr, h3⟩ := Metric.eventually_nhds_iff.1 h2
    exact ⟨r, hr, fun u hu => h3 hu⟩
  choose r hr hr2 using h1
  obtain ⟨δ, hδ, hL⟩ := lebesgue_number_lemma_of_metric hK
    (fun w => (Metric.isOpen_ball (x := w) (ε := r w)))
    (fun w _ => Set.mem_iUnion.2 ⟨w, Metric.mem_ball_self (hr w)⟩)
  refine ⟨δ / 2, half_pos hδ, fun u hu v _ huv => ?_⟩
  obtain ⟨w, hw⟩ := hL u hu
  have a1 := hr2 w u (hw (Metric.mem_ball_self hδ))
  have a2 := hr2 w v (hw (by
    rw [Metric.mem_ball, dist_comm, Real.dist_eq]; linarith))
  have hP : IsProbabilityMeasure P := h.independent.isProbabilityMeasure
  have i1 : ∀ x : ℝ, Integrable (fun ω => lik x (evid B A ρ 1 ω)) P := fun x =>
    (memLp_lik h x ρ 1 (p := 2) ENNReal.ofNat_ne_top).integrable one_le_two
  have a3 : ∫ ω, |lik u (evid B A ρ 1 ω) - lik v (evid B A ρ 1 ω)| ∂P ≤
      ∫ ω, |lik u (evid B A ρ 1 ω) - lik w (evid B A ρ 1 ω)| ∂P +
        ∫ ω, |lik v (evid B A ρ 1 ω) - lik w (evid B A ρ 1 ω)| ∂P := by
    have i2 : ∀ x y : ℝ, Integrable
        (fun ω => |lik x (evid B A ρ 1 ω) - lik y (evid B A ρ 1 ω)|) P := fun x y =>
      ((i1 x).sub (i1 y)).abs
    rw [← integral_add (i2 u w) (i2 v w)]
    refine integral_mono (i2 u v) ((i2 u w).add (i2 v w)) fun ω => ?_
    have := abs_sub_le (lik u (evid B A ρ 1 ω)) (lik w (evid B A ρ 1 ω)) (lik v (evid B A ρ 1 ω))
    rwa [abs_sub_comm (lik w (evid B A ρ 1 ω)) (lik v (evid B A ρ 1 ω))] at this
  linarith

theorem mean_bounds (h : IsBrownianFamily (Sum.elim B A) P) {α : ℝ} (hα : 0 ≤ α ∧ α ≤ 1) (ρ : ℝ)
    {K : Set ℝ} (hK : IsCompact K) : ∃ C : ℝ, 0 ≤ C ∧ ∀ F, IsBrownianPayoff P B A α F → ∀ u ∈ K,
      |∫ ω, F ω * lik u (evid B A ρ 1 ω) ∂P| ≤ C := by
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (continuous_value h hα ρ).continuousOn
  refine ⟨max C 0, le_max_right _ _, fun F hF u hu => ?_⟩
  rw [abs_of_nonneg]
  · exact ((value_dirac_spec h hα ρ u).2 F hF).trans
      ((le_abs_self _).trans ((hC u hu).trans (le_max_left _ _)))
  · refine integral_nonneg_of_ae ?_
    filter_upwards [hF.1] with ω hω
    exact mul_nonneg hω.1 (lik_pos _ _).le

/-- If the averaged means of every payoff under two strength laws differ by at most `η`, then the
value of the second is at most the value of the first plus `η`. -/
theorem value_close (h : IsBrownianFamily (Sum.elim B A) P) {α : ℝ} (hα : 0 ≤ α ∧ α ≤ 1) (ρ : ℝ)
    {K : Set ℝ} (hK : IsCompact K) {π π₀ : Measure ℝ} (hπ : IsStrengthLaw K π)
    (hπ₀ : IsStrengthLaw K π₀) {η : ℝ} (hc : ∀ F, IsBrownianPayoff P B A α F →
      |∫ u, ∫ ω, F ω * lik u (evid B A ρ 1 ω) ∂P ∂π -
        ∫ u, ∫ ω, F ω * lik u (evid B A ρ 1 ω) ∂P ∂π₀| ≤ η) :
    brownianValue P B A ρ α π₀ ≤ brownianValue P B A ρ α π + η := by
  have := hπ.1
  have := hπ₀.1
  obtain ⟨b, -, hb⟩ := exists_amp_ae (D := D) hK
  obtain ⟨F, hF, h1⟩ := (value_spec h hα (hb π₀ hπ₀) ρ).1
  have h2 := (value_spec h hα (hb π hπ) ρ).2.1 F hF
  rw [mean_eq h hα hK ρ hπ hF] at h2
  rw [mean_eq h hα hK ρ hπ₀ hF] at h1
  have h3 := (abs_le.1 (hc F hF)).1
  linarith

end Brownian

section Average

variable {D : ℕ} {R : Finset ℝ} {G : Grid D} {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  {B A : Fin D → ℝ≥0 → Ω → ℝ}

theorem continuous_signal (m n : ℕ) : Continuous (signal m n) := by
  unfold signal
  fun_prop

theorem continuous_power {m n : ℕ} (ν : {r // r ∈ R} → ℝ) (f : Rec R m n → ℝ) :
    Continuous fun u => power (signal m n u) ν f := by
  have h1 : Continuous fun θ : ℝ => power θ ν f := by
    unfold power alt
    fun_prop
  exact h1.comp (continuous_signal m n)

theorem avg_map {m n : ℕ} (ν : {r // r ∈ R} → ℝ) (π : Measure ℝ) {s : ℝ → ℝ} (hs : Measurable s)
    (f : Rec R m n → ℝ) :
    avgPower ν (π.map s) f = ∫ u, power (signal m n (s u)) ν f ∂π := by
  unfold avgPower
  exact integral_map hs.aemeasurable (continuous_power ν f).aestronglyMeasurable

theorem E0_likMix {m n : ℕ} {ν : {r // r ∈ R} → ℝ} {K : Set ℝ} (hK : IsCompact K) {π : Measure ℝ}
    (hπ : IsStrengthLaw K π) (Z : Rec R m n → Fin D → ℝ) (f : Rec R m n → ℝ) :
    ∫ u, E0 ν (fun ω => lik u (Z ω) * f ω) ∂π = E0 ν fun ω => likMix π (Z ω) * f ω := by
  have := hπ.1
  obtain ⟨b, -, hb⟩ := exists_amp_ae (D := D) hK
  unfold E0
  rw [integral_finsetSum _ fun ω _ =>
    ((integrable_lik (hb π hπ) (Z ω)).mul_const (f ω)).const_mul (p0 ν ω)]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [integral_const_mul, integral_mul_const]
  rfl

theorem continuous_E0_lik {m n : ℕ} (ν : {r // r ∈ R} → ℝ) (Z : Rec R m n → Fin D → ℝ)
    (f : Rec R m n → ℝ) : Continuous fun u => E0 ν fun ω => lik u (Z ω) * f ω := by
  unfold E0
  refine continuous_finsetSum _ fun ω _ => continuous_const.mul (Continuous.mul ?_ continuous_const)
  exact continuous_lik.comp (continuous_id.prodMk continuous_const)

/-- No randomized decision has a larger limiting average power than the Brownian value. -/
theorem avg_up (H : Approx R G lik) (hR : ∀ r ∈ R, 0 < r) (hcard : 2 ≤ R.card) {α : ℝ}
    (hα : 0 ≤ α ∧ α ≤ 1) {ν : {r // r ∈ R} → ℝ} (hν : FullLaw ν)
    (h : IsBrownianFamily (Sum.elim B A) P) {K : Set ℝ} (hK : IsCompact K) (hpos : ∀ u ∈ K, 0 < u)
    {s : ℕ → ℝ → ℝ} (hsm : ∀ n, Measurable (s n)) (hs : TendstoUniformlyOn s id atTop K)
    {νs : ℕ → {r // r ∈ R} → ℝ} (hlaw : ∀ i, IsLaw (νs i))
    (hlim : ∀ r, Tendsto (fun i => νs i r) atTop (𝓝 (ν r))) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in atTop, ∀ π, IsStrengthLaw K π → ∀ f ∈ randPayoffs R (G.m i) (G.n i) α,
      avgPower (νs i) (π.map (s i)) f ≤ brownianValue P B A (ratio ν) α π + ε := by
  set η := min (ε / 6) 1 with hη
  have hη0 : 0 < η := lt_min (by positivity) one_pos
  have hη1 : η ≤ 1 := min_le_right _ _
  have hηε : 6 * η ≤ ε := by have := min_le_left (ε / 6) (1 : ℝ); linarith
  obtain ⟨δ₁, hδ₁, e1⟩ := weight_equi H.ok hR hcard hν h hK (H.wgt K hK) hη0
  obtain ⟨δ₂, hδ₂, e2⟩ := lik_equi h (ratio ν) hK hη0
  obtain ⟨C, hC, e3⟩ := mean_bounds h hα (ratio ν) hK
  obtain ⟨N, hNf, hNl, hN⟩ := law_net hK (lt_min hδ₁ hδ₂) hη0 (C := max C 2)
    (hC.trans (le_max_left _ _))
  have e4 : ∀ π₀ ∈ N, ∀ᶠ i in atTop, ∀ f ∈ randPayoffs R (G.m i) (G.n i) α,
      E0 (νs i) (fun ω => likMix π₀ (Zd G i ω) * f ω) ≤
        brownianValue P B A (ratio ν) α π₀ + η := fun π₀ h0 => by
    have := (hNl π₀ h0).1
    obtain ⟨b, -, hb⟩ := exists_amp_ae (D := D) hK
    exact transfer_up (u := 0) (ℓ := fun _ z => likMix π₀ z) H.ok hR hcard hα hν h
      (likMix_wgt hK (hNl π₀ h0) _) (value_spec h hα (hb π₀ (hNl π₀ h0)) (ratio ν)).2.2 hlaw hlim hη0
  have e4' := (hNf.eventually_all (l := atTop) (p := fun π₀ i =>
    ∀ f ∈ randPayoffs R (G.m i) (G.n i) α, E0 (νs i) (fun ω => likMix π₀ (Zd G i ω) * f ω) ≤
        brownianValue P B A (ratio ν) α π₀ + η)).2 e4
  filter_upwards [e1 νs hlaw hlim, e4', H.moved hR hcard hK hpos hs hη0] with i i1 i2 i3 π hπ f hf
  obtain ⟨π₀, h0, hc⟩ := hN π hπ
  have hP := hπ.1
  set ψ : ℝ → ℝ := fun u => E0 (νs i) fun ω => lik u (Zd G i ω) * f ω with hψ
  have hψc : Continuous ψ := continuous_E0_lik _ _ _
  have j1 : ∀ u ∈ K, |power (signal (G.m i) (G.n i) (s i u)) (νs i) f - ψ u| ≤ η := fun u hu => by
    rw [power_eq]
    exact (mul_close (hlaw i) (X := fun ω => LR (signal (G.m i) (G.n i) (s i u)) ω)
      (Y := fun ω => lik u (Zd G i ω)) hf.1).trans (i3 (νs i) (hlaw i) u hu).2
  have j2 : ∀ u ∈ K, |power (signal (G.m i) (G.n i) (s i u)) (νs i) f| ≤ 1 := fun u hu => by
    have := power_unit (hlaw i) (i3 (νs i) (hlaw i) u hu).1 hf.1
    rw [abs_of_nonneg this.1]; exact this.2
  have j3 : ∀ u ∈ K, |ψ u| ≤ max C 2 := fun u hu => by
    have a1 := abs_le.1 (j1 u hu)
    have a2 := abs_le.1 (j2 u hu)
    exact (abs_le.2 ⟨by linarith, by linarith⟩ : |ψ u| ≤ 2).trans (le_max_right _ _)
  have j4 := hc ψ hψc.measurable j3 fun u hu v hv huv =>
    (mul_close (hlaw i) (X := fun ω => lik u (Zd G i ω)) (Y := fun ω => lik v (Zd G i ω)) hf.1).trans
      (i1 u hu v hv (huv.trans (min_le_left _ _)))
  have j5 := i2 π₀ h0 f hf
  rw [← E0_likMix hK (hNl π₀ h0)] at j5
  change ∫ u, ψ u ∂π₀ ≤ _ at j5
  have j6 := value_close h hα (ratio ν) hK hπ (hNl π₀ h0) (η := 2 * η) fun F hF =>
    hc _ (continuous_mean h hF (ratio ν)).measurable
      (fun u hu => (e3 F hF u hu).trans (le_max_left _ _)) fun u hu v hv huv =>
        (integral_unit_sub_le h hF (memLp_lik h u (ratio ν) 1 (p := 2) ENNReal.ofNat_ne_top)
          (memLp_lik h v (ratio ν) 1 (p := 2) ENNReal.ofNat_ne_top)).trans
          (e2 u hu v hv (huv.trans (min_le_right _ _)))
  have j7 : avgPower (νs i) (π.map (s i)) f ≤ ∫ u, (ψ u + η) ∂π := by
    rw [avg_map _ _ (hsm i)]
    refine law_mono hπ (law_integrable hπ
      ((continuous_power (νs i) f).measurable.comp (hsm i)) j2)
      ((law_integrable hπ hψc.measurable j3).add (integrable_const _)) fun u hu => ?_
    have := (abs_le.1 (j1 u hu)).2
    change _ ≤ ψ u + η
    linarith
  rw [integral_add (law_integrable hπ hψc.measurable j3) (integrable_const _), law_const hπ] at j7
  have j8 := (abs_le.1 j4).2
  linarith

/-- For each `ε > 0` there is one family of trading rules whose average power is eventually at least
the average mean of the given Brownian payoff minus `ε`, uniformly over the strength laws on `K`. -/
theorem avg_down (H : Approx R G lik) (hR : ∀ r ∈ R, 0 < r) (hcard : 2 ≤ R.card) {α : ℝ}
    (hα : 0 ≤ α ∧ α ≤ 1) {ν : {r // r ∈ R} → ℝ} (hν : FullLaw ν)
    (h : IsBrownianFamily (Sum.elim B A) P) {K : Set ℝ} (hK : IsCompact K) (hpos : ∀ u ∈ K, 0 < u)
    {F : Ω → ℝ} (hF : IsBrownianPayoff P B A α F) {ε : ℝ} (hε : 0 < ε) :
    ∃ y : (i : ℕ) → Fin (G.n i) → Rec R (G.m i) (G.n i) → ℝ, (∀ i, Good α (G.k₀ i) (y i)) ∧
      ∀ s : ℕ → ℝ → ℝ, (∀ n, Measurable (s n)) → TendstoUniformlyOn s id atTop K →
      ∀ νs : ℕ → {r // r ∈ R} → ℝ, (∀ i, IsLaw (νs i)) →
        (∀ r, Tendsto (fun i => νs i r) atTop (𝓝 (ν r))) → ∀ᶠ i in atTop,
          ∀ π, IsStrengthLaw K π → weightedMean P B A (ratio ν) π F - ε ≤
            avgPower (νs i) (π.map (s i)) (tradePayoff α (y i)) := by
  obtain ⟨y, hy, hy2⟩ := H.down hR hcard hα hν h hK hpos hF hε
  refine ⟨y, hy, fun s hsm hs νs hlaw hlim => ?_⟩
  filter_upwards [hy2 s hs νs hlaw hlim, H.moved hR hcard hK hpos hs one_pos] with i i1 i2 π hπ
  have hP := hπ.1
  have j2 : ∀ u ∈ K, |power (signal (G.m i) (G.n i) (s i u)) (νs i) (tradePayoff α (y i))| ≤ 1 :=
    fun u hu => by
      have := power_unit (hlaw i) (i2 (νs i) (hlaw i) u hu).1 (trade_unit α (y i))
      rw [abs_of_nonneg this.1]; exact this.2
  rw [avg_map _ _ (hsm i), mean_eq h hα hK _ hπ hF, ← law_const hπ ε,
    ← integral_sub (integrable_mean h hα hK _ hπ hF) (integrable_const _)]
  exact law_mono hπ ((integrable_mean h hα hK _ hπ hF).sub (integrable_const _))
    (law_integrable hπ ((continuous_power (νs i) (tradePayoff α (y i))).measurable.comp (hsm i)) j2) i1

/-- The two halves together, uniformly over all strength laws. -/
theorem avg_limit (H : Approx R G lik) (hR : ∀ r ∈ R, 0 < r) (hcard : 2 ≤ R.card) {α : ℝ}
    (hα : 0 ≤ α ∧ α ≤ 1) {ν : {r // r ∈ R} → ℝ} (hν : FullLaw ν)
    (h : IsBrownianFamily (Sum.elim B A) P) {K : Set ℝ} (hK : IsCompact K) (hpos : ∀ u ∈ K, 0 < u)
    {s : ℕ → ℝ → ℝ} (hsm : ∀ n, Measurable (s n)) (hs : TendstoUniformlyOn s id atTop K)
    {νs : ℕ → {r // r ∈ R} → ℝ} (hlaw : ∀ i, IsLaw (νs i))
    (hlim : ∀ r, Tendsto (fun i => νs i r) atTop (𝓝 (ν r))) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in atTop, ∀ π, IsStrengthLaw K π →
      (∀ f ∈ randPayoffs R (G.m i) (G.n i) α,
        avgPower (νs i) (π.map (s i)) f ≤ brownianValue P B A (ratio ν) α π + ε) ∧
      ∃ f ∈ tradePayoffs R (G.m i) (G.n i) α,
        brownianValue P B A (ratio ν) α π - ε ≤ avgPower (νs i) (π.map (s i)) f := by
  obtain ⟨b, -, hb⟩ := exists_amp_ae (D := D) hK
  obtain ⟨δ, hδ, e2⟩ := lik_equi h (ratio ν) hK (η := ε / 6) (by positivity)
  obtain ⟨C, hC, e3⟩ := mean_bounds h hα (ratio ν) hK
  obtain ⟨N, hNf, hNl, hN⟩ := law_net hK hδ (η := ε / 6) (by positivity) hC
  have e4 : ∀ π₀ ∈ N, ∀ᶠ i in atTop, ∀ π, IsStrengthLaw K π →
      (∀ F, IsBrownianPayoff P B A α F → |∫ u, ∫ ω, F ω * lik u (evid B A (ratio ν) 1 ω) ∂P ∂π -
        ∫ u, ∫ ω, F ω * lik u (evid B A (ratio ν) 1 ω) ∂P ∂π₀| ≤ 2 * (ε / 6)) →
      ∃ f ∈ tradePayoffs R (G.m i) (G.n i) α,
        brownianValue P B A (ratio ν) α π - ε ≤ avgPower (νs i) (π.map (s i)) f := fun π₀ h0 => by
    have := (hNl π₀ h0).1
    obtain ⟨F, hF, h1⟩ := (value_spec h hα (hb π₀ (hNl π₀ h0)) (ratio ν)).1
    obtain ⟨y, hy, hy2⟩ := avg_down H hR hcard hα hν h hK hpos hF (ε := ε / 6) (by positivity)
    filter_upwards [hy2 s hsm hs νs hlaw hlim] with i i1 π hπ hc
    refine ⟨_, ⟨y i, (hy i).adm, rfl⟩, ?_⟩
    have a1 := i1 π hπ
    have a2 := value_close h hα (ratio ν) hK (hNl π₀ h0) hπ fun F' hF' => by
      rw [abs_sub_comm]; exact hc F' hF'
    have a3 := (abs_le.1 (hc F hF)).1
    rw [mean_eq h hα hK _ hπ hF] at a1
    rw [mean_eq h hα hK _ (hNl π₀ h0) hF] at h1
    linarith
  have e4' := (hNf.eventually_all (l := atTop) (p := fun π₀ i => ∀ π, IsStrengthLaw K π →
      (∀ F, IsBrownianPayoff P B A α F → |∫ u, ∫ ω, F ω * lik u (evid B A (ratio ν) 1 ω) ∂P ∂π -
        ∫ u, ∫ ω, F ω * lik u (evid B A (ratio ν) 1 ω) ∂P ∂π₀| ≤ 2 * (ε / 6)) →
      ∃ f ∈ tradePayoffs R (G.m i) (G.n i) α,
        brownianValue P B A (ratio ν) α π - ε ≤ avgPower (νs i) (π.map (s i)) f)).2 e4
  filter_upwards [avg_up H hR hcard hα hν h hK hpos hsm hs hlaw hlim hε, e4'] with i i1 i2 π hπ
  refine ⟨i1 π hπ, ?_⟩
  obtain ⟨π₀, h0, hc⟩ := hN π hπ
  exact i2 π₀ h0 π hπ fun F hF => hc _ (continuous_mean h hF (ratio ν)).measurable
    (e3 F hF) fun u hu v hv huv =>
      (integral_unit_sub_le h hF (memLp_lik h u (ratio ν) 1 (p := 2) ENNReal.ofNat_ne_top)
        (memLp_lik h v (ratio ν) 1 (p := 2) ENNReal.ofNat_ne_top)).trans (e2 u hu v hv huv)

end Average

/-- **Best average power at fixed memory.** Fix `m ≥ 1` and a compact set `K` of positive strengths.
Let `s n` be Borel strength maps converging to the identity uniformly on `K`. The choice `s n = id`
gives the unperturbed statement. As `n → ∞`, the best power averaged over the strengths `s n u`,
`u ∼ π`, converges to `V(π)` for both classes, uniformly over all Borel probabilities `π` on `K`. -/
theorem fixed_memory_average_power.{u} (R : Finset ℝ) (hR : ∀ r ∈ R, 0 < r) (hcard : 2 ≤ R.card)
    (α : ℝ) (hα : 0 < α ∧ α < 1) (ν : {r // r ∈ R} → ℝ) (hν : FullLaw ν)
    (K : Set ℝ) (hK : IsCompact K) (hpos : ∀ u ∈ K, 0 < u) (m : ℕ) (hm : 1 ≤ m)
    (s : ℕ → ℝ → ℝ) (hs : ∀ n, Measurable (s n)) (hsK : TendstoUniformlyOn s id atTop K)
    (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (B A : Fin (2 ^ m) → ℝ≥0 → Ω → ℝ) (hW : IsBrownianFamily (Sum.elim B A) P) :
    ∀ ε > 0, ∀ᶠ n in atTop, ∀ π : Measure ℝ, IsStrengthLaw K π →
      |optAvgPower (tradePayoffs R m n α) ν (π.map (s n)) -
        brownianValue P B A (ratio ν) α π| < ε ∧
      |optAvgPower (randPayoffs R m n α) ν (π.map (s n)) -
        brownianValue P B A (ratio ν) α π| < ε := by
  intro ε hε
  have H := fixed_approx m R
  filter_upwards [avg_limit H hR hcard ⟨hα.1.le, hα.2.le⟩ hν hW hK hpos hs hsK (νs := fun _ => ν)
    (fun _ => hν.isLaw) (fun r => tendsto_const_nhds) (half_pos hε)] with n hn π hπ
  obtain ⟨h1, f, hf, h2⟩ := hn π hπ
  have h3 : ε / 2 < ε := half_lt_self hε
  exact ⟨(sSup_close (fun g hg => h1 g (trade_sub_rand R _ _ α hg)) ⟨f, hf, h2⟩).trans_lt h3,
    (sSup_close h1 ⟨f, trade_sub_rand R _ _ α hf, h2⟩).trans_lt h3⟩

end MartingalePowerUnknownTickSizesSynthesis
