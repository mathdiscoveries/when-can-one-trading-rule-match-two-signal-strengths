/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module


public import MartingalePowerUnknownTickSizesSynthesis.GapLocal
public import MartingalePowerUnknownTickSizesSynthesis.Loss

/-!
# Every genuine mixture of strengths has a strict gap

Here `0 < α < 1`, `0 < ρ < 1`, the dimension `D = 2 ^ m` is at least two, and the strengths lie in a
compact set of positive numbers. A payoff that is optimal for two different positive amplitudes
would have to move, on late events with a small conditional mean, in the best direction for both
amplitudes. No direction is best for both.
-/

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace MartingalePowerUnknownTickSizesSynthesis

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

section Family

variable {D : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {B A : Fin D → ℝ≥0 → Ω → ℝ}
  {α : ℝ} (h : IsBrownianFamily (Sum.elim B A) P)
include h

theorem tight_events (hα : 0 < α ∧ α < 1) {ρ a : ℝ} (hρ : 0 < ρ ∧ ρ < 1) (ha : 0 < a)
    {i₀ i₁ : Fin D} (hi : i₀ ≠ i₁) {F : Ω → ℝ}
    (hF : IsBrownianPayoff P B A α F) (hbin : ∀ᵐ ω ∂P, F ω = 0 ∨ F ω = 1)
    (hopt : ∀ F', IsBrownianPayoff P B A α F' →
      ∫ ω, F' ω * ch a (evid B A ρ 1 ω) ∂P ≤ ∫ ω, F ω * ch a (evid B A ρ 1 ω) ∂P) :
    ∃ τ > 0, ∃ z₀ ∈ Gen i₀ i₁ τ, ∃ y₀ : ℝ, 0 ≤ y₀ ∧ ∀ η > 0, ∀ Y₀ : ℝ, ∃ s : ℝ≥0, s < 1 ∧
      1 - (s : ℝ) ≤ η ∧ ∃ E, MeasurableSet[past (Sum.elim B A) s] E ∧ 0 < P.real E ∧
      ∃ Y : ℝ, Y₀ ≤ Y ∧ 0 < Y ∧ |√(1 - (s : ℝ)) * Y - y₀| ≤ η ∧
      ∀ ω ∈ E, dist (evid B A ρ s ω) z₀ ≤ η ∧ Real.exp (-Y ^ 2 / 2) ≤ cm P B A s F ω ∧
        cm P B A s F ω ≤ 2 * Real.exp (-Y ^ 2 / 2) := by
  have : IsProbabilityMeasure P := h.independent.isProbabilityMeasure
  have hρ2 : ρ ^ 2 ≤ 1 := by nlinarith [hρ.1, hρ.2]
  obtain ⟨τ, h0, h1, hτ⟩ := exists_generic h hα.2 hρ2 hi hF hbin
  set p := P.real {ω | F ω = 0 ∧ evid B A ρ 1 ω ∈ Gen i₀ i₁ τ} with hp
  have hp0 : 0 < p := ENNReal.toReal_pos hτ (measure_ne_top _ _)
  obtain ⟨Λ, hΛ⟩ := low_rare h hα hρ.1 ha i₀ hF hopt (M := 1 / (τ / 2)) (p := p / 4) (by positivity)
    (by positivity)
  -- a sequence of events
  have hseq : ∀ k : ℕ, ∃ (s : ℝ≥0) (z : Fin D → ℝ) (c : ℝ), s < 1 ∧
      1 - (s : ℝ) ≤ 1 / ((k : ℝ) + 1) ∧ z ∈ Gen i₀ i₁ (τ / 2) ∧ 0 < c ∧ c ≤ 1 / ((k : ℝ) + 1) ∧
      (1 - (s : ℝ)) * Real.log (1 / c) ≤ |Λ| + 1 ∧
      0 < P.real {ω | dist (evid B A ρ s ω) z ≤ 1 / ((k : ℝ) + 1) ∧ c ≤ cm P B A s F ω ∧
        cm P B A s F ω ≤ 2 * c} := fun k => by
    have hk : 0 < 1 / ((k : ℝ) + 1) := by positivity
    obtain ⟨s, hs, hsk, cs, hcs, hcsΛ, hP⟩ := exists_late_set h hρ2 (i₀ := i₀) (i₁ := i₁) hF h0 h1
      hp0 hp hΛ hk
    obtain ⟨z, hz, c, hc1, hc2, hc3⟩ := exists_late_point h hk hcs s hP
    have hc0 : 0 < c := by linarith
    refine ⟨s, z, c, hs, hsk, hz, hc0, hc2, ?_, hc3⟩
    have h3 : Real.log (1 / c) ≤ 1 + Real.log (1 / cs) := by
      have h4 : 1 / c ≤ Real.exp 1 * (1 / cs) := by
        have h5 := Real.add_one_le_exp (1 : ℝ)
        rw [div_le_iff₀ hc0]
        have h6 : 0 < 1 / cs := by positivity
        have h7 : cs * (1 / cs) = 1 := by field_simp
        calc (1 : ℝ) = cs * (1 / cs) := h7.symm
          _ ≤ (Real.exp 1 * c) * (1 / cs) := by
              refine mul_le_mul_of_nonneg_right ?_ h6.le
              nlinarith
          _ = _ := by ring
      calc _ ≤ Real.log (Real.exp 1 * (1 / cs)) := Real.log_le_log (by positivity) h4
        _ = _ := by rw [Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp]
    have h8 := mul_le_mul_of_nonneg_left h3 (one_sub_nonneg hs.le)
    have h9 := one_sub_le_one s
    have h10 := le_abs_self Λ
    linarith
  choose s z c hs hsk hz hc0 hck hcΛ hP using hseq
  set Y : ℕ → ℝ := fun k => √(2 * Real.log (1 / c k)) with hY
  set y : ℕ → ℝ := fun k => √(1 - (s k : ℝ)) * Y k with hy
  have hc1 : ∀ k, c k ≤ 1 := fun k => (hck k).trans (by
    rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) k])
  have hlog : ∀ k, 0 ≤ Real.log (1 / c k) := fun k =>
    Real.log_nonneg (by rw [le_div_iff₀ (hc0 k)]; linarith [hc1 k])
  have hYsq : ∀ k, Y k ^ 2 = 2 * Real.log (1 / c k) := fun k =>
    Real.sq_sqrt (by linarith [hlog k])
  have hexp : ∀ k, Real.exp (-Y k ^ 2 / 2) = c k := fun k => by
    rw [hYsq, Real.log_div one_ne_zero (hc0 k).ne', Real.log_one,
      show -(2 * (0 - Real.log (c k))) / 2 = Real.log (c k) by ring, Real.exp_log (hc0 k)]
  have hyb : ∀ k, y k ∈ Set.Icc 0 (2 * (|Λ| + 1)) := fun k => by
    refine ⟨mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), ?_⟩
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    have h3 : y k ^ 2 = 2 * ((1 - (s k : ℝ)) * Real.log (1 / c k)) := by
      simp only [hy]
      rw [mul_pow, hYsq, Real.sq_sqrt (one_sub_nonneg (hs k).le)]; ring
    rw [h3]
    nlinarith [hcΛ k, abs_nonneg Λ]
  have hYlim : Tendsto Y atTop atTop := by
    have h3 : Tendsto (fun k : ℕ => √(2 * Real.log ((k : ℝ) + 1))) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp ((Real.tendsto_log_atTop.comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).const_mul_atTop two_pos)
    refine tendsto_atTop_mono (fun k => ?_) h3
    refine Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) ?_)
      two_pos.le)
    rw [le_div_iff₀ (hc0 k)]
    have := hck k
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  obtain ⟨⟨z₀, y₀⟩, ⟨hz₀, hy₀⟩, φ, hφ, hlim⟩ :=
    ((isCompact_Gen i₀ i₁ (τ / 2)).prod (isCompact_Icc (a := (0 : ℝ)) (b := 2 * (|Λ| + 1)))).tendsto_subseq
      (x := fun k => (z k, y k)) fun k => ⟨hz k, hyb k⟩
  have l1 : Tendsto (fun k => z (φ k)) atTop (𝓝 z₀) := (continuous_fst.tendsto _).comp hlim
  have l2 : Tendsto (fun k => y (φ k)) atTop (𝓝 y₀) := (continuous_snd.tendsto _).comp hlim
  refine ⟨τ / 2, by positivity, z₀, hz₀, y₀, hy₀.1, fun η hη Y₀ => ?_⟩
  have l3 : Tendsto (fun k : ℕ => 1 / (((φ k : ℕ) : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
  obtain ⟨k, ⟨k1, k2⟩, k3, k4⟩ := (((Metric.tendsto_nhds.1 l1 (η / 2) (by positivity)).and
    (Metric.tendsto_nhds.1 l2 η hη)).and ((l3.eventually_lt_const (show 0 < η / 2 by positivity)).and
    ((hYlim.comp hφ.tendsto_atTop).eventually_ge_atTop (max Y₀ 1)))).exists
  have k5 : max Y₀ 1 ≤ Y (φ k) := k4
  refine ⟨s (φ k), hs _, by linarith [hsk (φ k)],
    {ω | dist (evid B A ρ (s (φ k)) ω) (z (φ k)) ≤ 1 / (((φ k : ℕ) : ℝ) + 1) ∧
      c (φ k) ≤ cm P B A (s (φ k)) F ω ∧ cm P B A (s (φ k)) F ω ≤ 2 * c (φ k)}, ?_, hP _,
    Y (φ k), (le_max_left _ _).trans k5, one_pos.trans_le ((le_max_right _ _).trans k5), ?_, ?_⟩
  · have mz : Measurable[past (Sum.elim B A) (s (φ k))] (evid B A ρ (s (φ k))) :=
      measurable_past_evid (B := B) (A := A) (t := s (φ k)) (s := s (φ k)) ρ le_rfl
    have mc := measurable_cm (P := P) (B := B) (A := A) (s (φ k)) F
    exact (mz (Metric.isClosed_closedBall (x := z (φ k))
      (ε := 1 / (((φ k : ℕ) : ℝ) + 1))).measurableSet).inter
      ((mc measurableSet_Ici).inter (mc measurableSet_Iic))
  · rw [← Real.dist_eq]; exact k2.le
  · rintro ω ⟨m1, m2, m3⟩
    rw [hexp]
    refine ⟨?_, m2, m3⟩
    linarith [dist_triangle (evid B A ρ (s (φ k)) ω) (z (φ k)) z₀]

set_option maxHeartbeats 1000000 in
-- One long estimate with many nonlinear side goals.
/-- For `0 < α < 1`, `0 < ρ < 1` and dimension at least two, no payoff with values `0` and `1` is
optimal for two different positive amplitudes. -/
theorem no_common_optimizer (hα : 0 < α ∧ α < 1) {ρ a b : ℝ} (hρ : 0 < ρ ∧ ρ < 1) (ha : 0 < a)
    (hab : a < b) {i₀ i₁ : Fin D} (hi : i₀ ≠ i₁) {F : Ω → ℝ}
    (hF : IsBrownianPayoff P B A α F) (hbin : ∀ᵐ ω ∂P, F ω = 0 ∨ F ω = 1)
    (hopta : ∀ F', IsBrownianPayoff P B A α F' →
      ∫ ω, F' ω * ch a (evid B A ρ 1 ω) ∂P ≤ ∫ ω, F ω * ch a (evid B A ρ 1 ω) ∂P)
    (hoptb : ∀ F', IsBrownianPayoff P B A α F' →
      ∫ ω, F' ω * ch b (evid B A ρ 1 ω) ∂P ≤ ∫ ω, F ω * ch b (evid B A ρ 1 ω) ∂P) : False := by
  have : IsProbabilityMeasure P := h.independent.isProbabilityMeasure
  obtain ⟨τ, hτ, z₀, hz₀, y₀, hy₀, hev⟩ := tight_events h hα hρ ha hi hF hbin hopta
  have hz0 : z₀ i₀ ≠ 0 := abs_pos.1 (hτ.trans_le hz₀.1)
  have hz1 : z₀ i₁ ≠ 0 := abs_pos.1 (hτ.trans_le hz₀.2.1)
  have hz01 : |z₀ i₀| ≠ |z₀ i₁| := sub_ne_zero.1 (abs_pos.1 (hτ.trans_le hz₀.2.2.1))
  obtain ⟨ea, eb, hea, heb, hga, hgb, κ, hκ, hκS, ϖ, hϖ, hdir⟩ :=
    exists_direction_gap hρ.1 ha hab hz0 hz1 hz01 hy₀
  set ga := gA ρ a z₀ y₀ ea with hgadef
  set gb := gA ρ b z₀ y₀ eb with hgbdef
  set ζ := min (min ga gb) (κ / 8) with hζ
  have hζ0 : 0 < ζ := lt_min (lt_min hga hgb) (by positivity)
  have hζa : ζ ≤ ga := (min_le_left _ _).trans (min_le_left _ _)
  have hζb : ζ ≤ gb := (min_le_left _ _).trans (min_le_right _ _)
  have hζκ : ζ ≤ κ / 8 := min_le_right _ _
  -- continuity of the two chosen gains
  have hcont : ∀ (c : ℝ) (e : Fin D → ℝ), ∃ ϖ' > 0, ∀ z' y', dist z' z₀ ≤ ϖ' → |y' - y₀| ≤ ϖ' →
      gA ρ c z₀ y₀ e - ζ ≤ gA ρ c z' y' e := fun c e => by
    have h1 : Continuous fun p : (Fin D → ℝ) × ℝ => gA ρ c p.1 p.2 e :=
      (continuous_gA ρ c).comp (continuous_fst.prodMk (continuous_snd.prodMk continuous_const))
    obtain ⟨ϖ', h2, h3⟩ := Metric.continuousAt_iff.1 (h1.continuousAt (x := (z₀, y₀))) ζ hζ0
    refine ⟨ϖ' / 2, by positivity, fun z' y' h4 h5 => ?_⟩
    have h6 := h3 (x := (z', y')) (by
      rw [Prod.dist_eq]
      refine max_lt (by simp only; linarith) ?_
      simp only [Real.dist_eq]; linarith)
    rw [Real.dist_eq] at h6
    have := abs_lt.1 h6
    simp only at this
    linarith
  obtain ⟨ϖa, hϖa, hca⟩ := hcont a ea
  obtain ⟨ϖb, hϖb, hcb⟩ := hcont b eb
  -- the radius factor
  set ξ := min (min 1 (ϖ / (2 * (y₀ + 1)))) (κ / (2 * (ga + gb))) with hξ
  have hξ0 : 0 < ξ := lt_min (lt_min one_pos (by positivity)) (by positivity)
  have hξ1 : ξ ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have hξ2 : ξ * (y₀ + 1) ≤ ϖ / 2 := by
    have := (min_le_left (min 1 (ϖ / (2 * (y₀ + 1)))) (κ / (2 * (ga + gb)))).trans (min_le_right _ _)
    rw [← hξ, le_div_iff₀ (by positivity)] at this
    linarith
  have hξ3 : ξ * (ga + gb) ≤ κ / 2 := by
    have := min_le_right (min 1 (ϖ / (2 * (y₀ + 1)))) (κ / (2 * (ga + gb)))
    rw [← hξ, le_div_iff₀ (by positivity)] at this
    linarith
  set δ := ξ / 4 with hδ
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ < 1 := by linarith
  set θ := (1 + δ) / (1 - δ) with hθ
  have h1δ : 0 < 1 - δ := by linarith
  have hθ1 : 1 ≤ θ := by rw [hθ, le_div_iff₀ h1δ]; linarith
  have hθ2 : θ ≤ 1 + ξ := by rw [hθ, div_le_iff₀ h1δ]; nlinarith
  set M := ‖z₀‖ + 1 with hM
  obtain ⟨K, hK, hup⟩ := gain_upper h (α := α) (M := M) (R₁ := 2 * (y₀ + 1)) ha.le (ha.trans hab).le
    hρ hδ0 hδ1
  -- the event
  set η := min (min 1 (ϖ / 4)) (min (min ϖa ϖb / 2) ((min ϖa ϖb / 8) ^ 2)) with hη
  have hϖm : 0 < min ϖa ϖb := lt_min hϖa hϖb
  have hη0 : 0 < η := lt_min (lt_min one_pos (by positivity)) (lt_min (by positivity) (by positivity))
  have hη1 : η ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have hη2 : η ≤ ϖ / 4 := (min_le_left _ _).trans (min_le_right _ _)
  have hη3 : η ≤ min ϖa ϖb / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hη4 : η ≤ (min ϖa ϖb / 8) ^ 2 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨s, hs, hsη, E, hE, hPE, Y, hY0, hYpos, hYy, hEω⟩ :=
    hev η hη0 (max 5 (4 * (4 * (ga + gb) + K + 1) / κ))
  have hY5 : 5 ≤ Y := (le_max_left _ _).trans hY0
  have hYκ : 4 * (4 * (ga + gb) + K + 1) ≤ Y * κ := by
    have := (le_max_right _ _).trans hY0
    rwa [div_le_iff₀ hκ] at this
  set q := √(1 - (s : ℝ)) with hq
  have hq0 : 0 < q := Real.sqrt_pos.2 (one_sub_pos hs)
  have hq1 : q ≤ min ϖa ϖb / 8 := (Real.sqrt_le_sqrt (hsη.trans hη4)).trans
    (by rw [Real.sqrt_sq (by positivity)])
  have hYy' := abs_le.1 hYy
  have hEZ : ∀ ω ∈ E, ∀ i, |evid B A ρ s ω i| ≤ M := fun ω hω i => by
    have h1 := (dist_le_pi_dist (evid B A ρ s ω) z₀ i).trans ((hEω ω hω).1.trans hη1)
    rw [Real.dist_eq] at h1
    have h2 := norm_le_pi_norm z₀ i
    rw [Real.norm_eq_abs] at h2
    have h3 := abs_sub_abs_le_abs_sub (evid B A ρ s ω i) (z₀ i)
    linarith
  set c := ∫ ω, E.indicator 1 ω * F ω ∂P with hc
  have hcP : P.real E * Real.exp (-Y ^ 2 / 2) ≤ c := by
    have h1 : ∫ ω, E.indicator 1 ω * cm P B A s F ω ∂P = c :=
      integral_mul_cm h (hF.memLp h) (measurable_ind h hE) (by
        simpa using memLp_ind_mul h hE (memLp_const (1 : ℝ)))
    have mE : MeasurableSet E := h.past_le s _ hE
    have h2 : ∫ ω, E.indicator 1 ω * Real.exp (-Y ^ 2 / 2) ∂P =
        P.real E * Real.exp (-Y ^ 2 / 2) := by
      rw [integral_mul_const, integral_indicator_one mE]
    rw [← h1, ← h2]
    refine integral_mono ((memLp_ind_mul h hE (memLp_const _)).integrable (by norm_num))
      ((memLp_ind_mul h hE (memLp_cm h hF s)).integrable (by norm_num)) fun ω => ?_
    by_cases hω : ω ∈ E
    · simpa [Set.indicator_of_mem hω] using (hEω ω hω).2.1
    · simp [Set.indicator_of_notMem hω]
  have hc0 : 0 < c := lt_of_lt_of_le (mul_pos hPE (Real.exp_pos _)) hcP
  -- lower bounds
  have hlow : ∀ (x : ℝ) (e : Fin D → ℝ) (ϖ' : ℝ), min ϖa ϖb ≤ ϖ' → (∀ z' y', dist z' z₀ ≤ ϖ' →
      |y' - y₀| ≤ ϖ' → gA ρ x z₀ y₀ e - ζ ≤ gA ρ x z' y' e) → ζ ≤ gA ρ x z₀ y₀ e →
      ∑ i, e i ^ 2 = 1 →
      (∀ F', IsBrownianPayoff P B A α F' →
        ∫ ω, F' ω * ch x (evid B A ρ 1 ω) ∂P ≤ ∫ ω, F ω * ch x (evid B A ρ 1 ω) ∂P) →
      q * (Y - 4) * (gA ρ x z₀ y₀ e - ζ) * c ≤
        ∫ ω, E.indicator 1 ω * F ω * (ch x (evid B A ρ 1 ω) - ch x (evid B A ρ s ω)) ∂P :=
    fun x e ϖ' hϖ' hcx hζx he hopt =>
      gain_lower h hF hopt hs he hE (by linarith) (fun ω hω => (hEω ω hω).2)
        (sub_nonneg.2 hζx) fun ω hω => hcx _ _ (by linarith [(hEω ω hω).1]) (by
          rw [← hq, abs_le]
          constructor <;> nlinarith)
  have l1 := hlow a ea ϖa (min_le_left _ _) hca hζa hea hopta
  have l2 := hlow b eb ϖb (min_le_right _ _) hcb hζb heb hoptb
  -- upper bound
  have hqY0 : 0 ≤ q * Y := by positivity
  have hqY : q * Y ≤ y₀ + 1 := by linarith
  have hRy : |q * (θ * Y) - y₀| ≤ ϖ := by
    have h1 : q * (θ * Y) - y₀ = (θ - 1) * (q * Y) + (q * Y - y₀) := by ring
    have h2 : (θ - 1) * (q * Y) ≤ ξ * (y₀ + 1) := by
      refine mul_le_mul (by linarith) hqY hqY0 hξ0.le
    have h3 : 0 ≤ (θ - 1) * (q * Y) := mul_nonneg (by linarith) hqY0
    rw [h1, abs_le]
    constructor <;> linarith
  have u1 := hup s hs E hE hEZ Y hYpos (by
      calc q * (θ * Y) = θ * (q * Y) := by ring
        _ ≤ 2 * (y₀ + 1) := mul_le_mul (by linarith) hqY hqY0 (by norm_num))
    F hF hcP (ga + gb - κ) (by linarith) fun ω hω x hx =>
      hdir _ _ (by linarith [(hEω ω hω).1]) hRy x hx
  have h1 := (add_le_add l1 l2).trans u1
  have h2 : q * c * ((Y - 4) * (ga + gb - 2 * ζ)) ≤ q * c * (θ * Y * (ga + gb - κ) + K) := by
    calc _ = q * (Y - 4) * (ga - ζ) * c + q * (Y - 4) * (gb - ζ) * c := by ring
      _ ≤ _ := h1
      _ = _ := by ring
  have h3 := le_of_mul_le_mul_left h2 (by positivity)
  have h4 : θ * (ga + gb - κ) ≤ ga + gb - κ / 2 := by
    calc _ ≤ (1 + ξ) * (ga + gb - κ) := mul_le_mul_of_nonneg_right hθ2 (by linarith)
      _ ≤ _ := by nlinarith [mul_pos hξ0 hκ]
  have h5 : θ * Y * (ga + gb - κ) ≤ Y * (ga + gb - κ / 2) := by
    calc _ = Y * (θ * (ga + gb - κ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h4 hYpos.le
  have h6 : (Y - 4) * (ga + gb - κ / 4) ≤ (Y - 4) * (ga + gb - 2 * ζ) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  nlinarith

end Family

theorem amp_strictMono {D : ℕ} (hD : 0 < D) {u v : ℝ} (hu : 0 < u) (huv : u < v) :
    0 < amp D u ∧ amp D u < amp D v := by
  have h1 : 0 < √(2 / (D : ℝ)) := Real.sqrt_pos.2 (by positivity)
  exact ⟨Real.sqrt_pos.2 (by positivity),
    Real.sqrt_lt_sqrt (by positivity) (mul_lt_mul_of_pos_right huv h1)⟩

/-- **Every genuine mixture of strengths has a strict gap.** For `0 < ρ < 1`, `m ≥ 1` and any Borel
probability `π` on a compact set of positive strengths that is not a point mass, the adaptation gap
of `π` is strictly positive. -/
theorem mixture_gap_pos.{u} (ρ : ℝ) (hρ : 0 < ρ ∧ ρ < 1)
    (α : ℝ) (hα : 0 < α ∧ α < 1) (m : ℕ) (hm : 1 ≤ m)
    (K : Set ℝ) (hK : IsCompact K) (hpos : ∀ u ∈ K, 0 < u)
    (π : Measure ℝ) (hπ : IsStrengthLaw K π) (hmix : ∀ u, π ≠ Measure.dirac u)
    (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (B A : Fin (2 ^ m) → ℝ≥0 → Ω → ℝ) (hW : IsBrownianFamily (Sum.elim B A) P) :
    0 < adaptationGap P B A ρ α π := by
  have hα' : 0 ≤ α ∧ α ≤ 1 := ⟨hα.1.le, hα.2.le⟩
  have hD : 0 < 2 ^ m := by positivity
  have : IsProbabilityMeasure π := hπ.1
  obtain ⟨⟨F, hF, hFv, hFb, -⟩, -⟩ :=
    brownian_optimizer_and_duality ρ hρ α hα m hm K hK hpos π hπ Ω P B A hW
  set f : ℝ → ℝ := fun u => brownianValue P B A ρ α (Measure.dirac u) -
    ∫ ω, F ω * lik u (evid B A ρ 1 ω) ∂P with hf
  have hf0 : ∀ u, 0 ≤ f u := fun u => sub_nonneg.2 ((value_dirac_spec hW hα' ρ u).2 F hF)
  have i1 := integrable_value hW hα' hK ρ hπ
  have i2 := integrable_mean hW hα' hK ρ hπ hF
  have e1 : ∫ u, f u ∂π = adaptationGap P B A ρ α π := by
    rw [hf, integral_sub i1 i2, ← mean_eq hW hα' hK ρ hπ hF, hFv]; rfl
  rw [← e1]
  refine lt_of_le_of_ne (integral_nonneg hf0) fun h0 => ?_
  have h1 : f =ᵐ[π] 0 := (integral_eq_zero_iff_of_nonneg hf0 (i1.sub i2)).1 h0.symm
  have h2 : ∀ᵐ u ∂π, u ∈ K ∧ f u = 0 := (ae_mem_of_strengthLaw hπ).and h1
  -- two distinct strengths with the same optimizer
  obtain ⟨u, hu, hfu⟩ := h2.exists
  have h3 : ∃ v, v ≠ u ∧ v ∈ K ∧ f v = 0 := by
    by_contra hcon
    push Not at hcon
    have h4 : ∀ᵐ v ∂π, v = u := h2.mono fun v hv => by
      by_contra hne
      exact hcon v hne hv.1 hv.2
    refine hmix u ?_
    have h5 : π {u}ᶜ = 0 := h4
    refine Measure.ext fun T hT => ?_
    rw [Measure.dirac_apply' _ hT]
    by_cases hut : u ∈ T
    · rw [Set.indicator_of_mem hut, Pi.one_apply, ← prob_compl_eq_zero_iff hT]
      refine measure_mono_null (fun v hv => ?_) h5
      rintro rfl
      exact hv hut
    · rw [Set.indicator_of_notMem hut]
      refine measure_mono_null (fun v hv => ?_) h5
      rintro rfl
      exact hut hv
  obtain ⟨v, hvu, hv, hfv⟩ := h3
  have hopt : ∀ w, f w = 0 → ∀ F', IsBrownianPayoff P B A α F' →
      ∫ ω, F' ω * ch (amp (2 ^ m) w) (evid B A ρ 1 ω) ∂P ≤
        ∫ ω, F ω * ch (amp (2 ^ m) w) (evid B A ρ 1 ω) ∂P := fun w hw F' hF' => by
    have h4 := (value_dirac_spec hW hα' ρ w).2 F' hF'
    have h5 : ∫ ω, F ω * lik w (evid B A ρ 1 ω) ∂P =
      brownianValue P B A ρ α (Measure.dirac w) := (sub_eq_zero.1 hw).symm
    rw [← h5] at h4
    have h6 : ∀ G : Ω → ℝ, ∫ ω, G ω * lik w (evid B A ρ 1 ω) ∂P =
        Real.exp (-((2 ^ m : ℕ) : ℝ) * amp (2 ^ m) w ^ 2 / 2) *
          ∫ ω, G ω * ch (amp (2 ^ m) w) (evid B A ρ 1 ω) ∂P := fun G => by
      rw [← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun ω => by simp only [lik_eq]; ring)
    rw [h6, h6] at h4
    exact le_of_mul_le_mul_left h4 (Real.exp_pos _)
  have h2m : 2 ≤ 2 ^ m := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
  have hi : (⟨0, by omega⟩ : Fin (2 ^ m)) ≠ ⟨1, by omega⟩ := by simp
  rcases lt_or_gt_of_ne hvu with h7 | h7
  · obtain ⟨a0, a1⟩ := amp_strictMono hD (hpos v hv) h7
    exact no_common_optimizer hW hα hρ a0 a1 hi hF hFb (hopt v hfv) (hopt u hfu)
  · obtain ⟨a0, a1⟩ := amp_strictMono hD (hpos u hu) h7
    exact no_common_optimizer hW hα hρ a0 a1 hi hF hFb (hopt u hfu) (hopt v hfv)

/-- For `0 < ρ < 1`, `0 < α < 1` and `m ≥ 1`, the limiting loss over a compact set of positive
strengths with at least two points is strictly positive. -/
theorem brownianLoss_pos {ρ : ℝ} (hρ : 0 < ρ ∧ ρ < 1) {α : ℝ} (hα : 0 < α ∧ α < 1) {m : ℕ}
    (hm : 1 ≤ m) {K : Set ℝ} (hK : IsCompact K) (hpos : ∀ u ∈ K, 0 < u) (htwo : K.Nontrivial)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {B A : Fin (2 ^ m) → ℝ≥0 → Ω → ℝ} (hW : IsBrownianFamily (Sum.elim B A) P) :
    0 < brownianLoss P B A ρ α K := by
  obtain ⟨u, hu, v, hv, huv⟩ := htwo
  have hα' : 0 ≤ α ∧ α ≤ 1 := ⟨hα.1.le, hα.2.le⟩
  set π : Measure ℝ := (1 / 2 : ℝ≥0∞) • Measure.dirac u + (1 / 2 : ℝ≥0∞) • Measure.dirac v with hπd
  have hh : (1 / 2 : ℝ≥0∞) + 1 / 2 = 1 := by simpa using ENNReal.add_halves 1
  have hπ : IsStrengthLaw K π := by
    constructor
    · constructor
      simp only [hπd, Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one, hh]
    · simp [hπd, Measure.dirac_apply' _ hK.measurableSet.compl, hu, hv]
  refine lt_of_lt_of_le (mixture_gap_pos ρ hρ α hα m hm K hK hpos π hπ (fun w hw => ?_) Ω P B A hW)
    (gap_le_loss hW hα' hK ρ hπ)
  have h1 : ∀ x : ℝ, x ≠ w → π {x} = 0 := fun x hx => by
    rw [hw, Measure.dirac_apply' _ (measurableSet_singleton x)]
    simp [hx.symm]
  have hhalf : (2 : ℝ≥0∞)⁻¹ ≠ 0 := by simp
  by_cases huw : u = w
  · have := h1 v fun h2 => huv (huw.trans h2.symm)
    simp [hπd] at this
  · have := h1 u huw
    simp [hπd] at this

end MartingalePowerUnknownTickSizesSynthesis
