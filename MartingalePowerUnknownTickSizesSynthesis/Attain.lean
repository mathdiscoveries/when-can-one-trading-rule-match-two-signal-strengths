/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module


public import MartingalePowerUnknownTickSizesSynthesis.FixedLoss
public import MartingalePowerUnknownTickSizesSynthesis.Grow

/-!
# Attainment at fixed memory without knowing the magnitude law
-/

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace MartingalePowerUnknownTickSizesSynthesis

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators Classical NNReal ENNReal

section Finite

variable {R : Finset ℝ} {m n : ℕ} {ν : {r // r ∈ R} → ℝ} {α : ℝ}

theorem continuous_LRx (m n : ℕ) (x : ℕ → Bool) :
    Continuous fun u => LRx m n (signal m n u) x := by
  have h1 : Continuous fun θ : ℝ => LRx m n θ x := by
    unfold LRx
    fun_prop
  exact h1.comp (continuous_signal m n)

/-- The average power is one mean against the averaged likelihood ratio. -/
theorem avg_eq {K : Set ℝ} (hK : IsCompact K) {π : Measure ℝ} (hπ : IsStrengthLaw K π)
    (f : Rec R m n → ℝ) :
    avgPower ν π f = E0 ν fun ω => (∫ u, LRx m n (signal m n u) (sig ω) ∂π) * f ω := by
  have hi : ∀ x : ℕ → Bool, Integrable (fun u => LRx m n (signal m n u) x) π := fun x => by
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (continuous_LRx m n x).continuousOn
    exact law_integrable hπ (continuous_LRx m n x).measurable hC
  unfold avgPower
  simp only [power_eq, LR_x]
  unfold E0
  rw [integral_finsetSum _ fun ω _ => ((hi (sig ω)).mul_const (f ω)).const_mul (p0 ν ω)]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [integral_const_mul, integral_mul_const]

theorem avg_unit (hν : IsLaw ν) {K : Set ℝ} (hK : ∀ u ∈ K, |signal m n u| < 1) {π : Measure ℝ}
    (hπ : IsStrengthLaw K π) {f : Rec R m n → ℝ} (hf : ∀ ω, 0 ≤ f ω ∧ f ω ≤ 1) :
    avgPower ν π f ≤ 1 := by
  have hP := hπ.1
  unfold avgPower
  rw [← law_const hπ 1]
  refine law_mono hπ (law_integrable hπ (continuous_power ν f).measurable (C := 1) fun u hu => ?_)
    (integrable_const _) fun u hu => (power_unit hν (hK u hu) hf).2
  have := power_unit hν (hK u hu) hf
  rw [abs_of_nonneg this.1]; exact this.2

end Finite

/-- One learned family reaches the smallest worst-case loss. -/
theorem attain_loss (R : Finset ℝ) (hR : ∀ r ∈ R, 0 < r) (hcard : 2 ≤ R.card)
    (α : ℝ) (hα : 0 < α ∧ α < 1) (K : Set ℝ) (hK : IsCompact K) (hpos : ∀ u ∈ K, 0 < u)
    (hne : K.Nonempty) (m : ℕ) :
    ∃ y : (n : ℕ) → Fin n → Rec R m n → ℝ, (∀ n, Adm α (y n)) ∧
      ∀ ν : {r // r ∈ R} → ℝ, FullLaw ν → ∀ ε > 0, ∀ᶠ n in atTop, ∀ u ∈ K,
        optPower (randPayoffs R m n α) (signal m n u) ν - minLoss (randPayoffs R m n α) α ν K - ε ≤
          power (signal m n u) ν (tradePayoff α (y n)) := by
  have hα0 := hα.1.le
  have hα' : 0 ≤ α ∧ α ≤ 1 := ⟨hα.1.le, hα.2.le⟩
  have H := fixed_approx m R
  obtain ⟨Y, hY, hY2⟩ := learn (R := R) hα0 (U := ℝ) (fun _ => K) (fun _ _ _ _ => subset_rfl)
    (fun m n u => LRx m n (signal m n u))
    (fun m n ν u => optPower (randPayoffs R m n α) (signal m n u) ν -
      minLoss (randPayoffs R m n α) α ν K)
    {((fun _ => m), fun i => i)} (fun q hq => by rw [Set.mem_singleton_iff.1 hq]; exact tendsto_id)
    (fun q hq ε hε => by
      obtain rfl := Set.mem_singleton_iff.1 hq
      filter_upwards [H.small K hK] with i hi u hu
      have hi' : ∀ u ∈ K, |signal m i u| < 1 := hi
      refine ⟨fun ω => ?_, fun ν hν => ?_⟩
      · rw [← LR_x]; exact LR_nonneg (hi' u hu) ω
      · have a1 := (opt_unit (m := m) (n := i) hα0 hν (hi' u hu) subset_rfl (rand_nonempty hα0)).2.2
        have a2 := min_nonneg (m := m) (n := i) hα0 hν hi' (subset_rfl (a := randPayoffs R m i α))
        exact (sub_le_self _ a2).trans a1)
    (fun q hq ν hν ε hε => by
      obtain rfl := Set.mem_singleton_iff.1 hq
      obtain ⟨Ω, mΩ, P, _, B, A, hW⟩ := exists_brownianPair.{0} (2 ^ m)
      obtain ⟨y, hy, hy2⟩ := loss_upper H hR hcard hα' hν hW hK hpos hne (half_pos hε)
      refine ⟨y, hy, fun νs hlaw hlim => ?_⟩
      filter_upwards [hy2 _ (fun _ => measurable_id) (unif_id K) νs hlaw hlim,
        min_close H hR hcard hα' hν hW hK hpos hne (fun _ => measurable_id) (unif_id K) hlaw hlim
          (half_pos hε), H.small K hK] with i i1 i2 i3 u hu
      have a2 := (abs_le.1 (i2 _ (trade_sub_rand R _ _ α) subset_rfl)).1
      rw [Set.image_id] at i1 a2
      have a3 := le_worst hα0 (hlaw i) i3 (trade_sub_rand R _ _ α ⟨y i, (hy i).adm, rfl⟩) hu
      simp only [← LR_x, ← power_eq]
      change optPower (randPayoffs R m i α) (signal m i u) (νs i) -
        power (signal m i u) (νs i) (tradePayoff α (y i)) ≤
          worstLoss α (νs i) K (tradePayoff α (y i)) at a3
      change -(ε / 2) ≤ minLoss (randPayoffs R m i α) α (νs i) K - _ at a2
      change worstLoss α (νs i) K (tradePayoff α (y i)) ≤ _ at i1
      change optPower (randPayoffs R m i α) (signal m i u) (νs i) -
        minLoss (randPayoffs R m i α) α (νs i) K - ε ≤
          power (signal m i u) (νs i) (tradePayoff α (y i))
      linarith)
  refine ⟨fun n => Y m n, fun n => hY m n, fun ν hν ε hε => ?_⟩
  filter_upwards [hY2 _ (Set.mem_singleton _) ν hν ε hε] with n hn u hu
  have := hn u hu
  simp only [← LR_x, ← power_eq] at this
  exact this

/-- One learned family reaches the best average power for a given strength law. -/
theorem attain_avg (R : Finset ℝ) (hR : ∀ r ∈ R, 0 < r) (hcard : 2 ≤ R.card)
    (α : ℝ) (hα : 0 < α ∧ α < 1) (K : Set ℝ) (hK : IsCompact K) (hpos : ∀ u ∈ K, 0 < u)
    (m : ℕ) (π : Measure ℝ) (hπ : IsStrengthLaw K π) :
    ∃ y : (n : ℕ) → Fin n → Rec R m n → ℝ, (∀ n, Adm α (y n)) ∧
      ∀ ν : {r // r ∈ R} → ℝ, FullLaw ν → ∀ ε > 0, ∀ᶠ n in atTop,
        optAvgPower (randPayoffs R m n α) ν π - ε ≤ avgPower ν π (tradePayoff α (y n)) := by
  have hα0 := hα.1.le
  have hα' : 0 ≤ α ∧ α ≤ 1 := ⟨hα.1.le, hα.2.le⟩
  have hP := hπ.1
  have H := fixed_approx m R
  obtain ⟨Y, hY, hY2⟩ := learn (R := R) hα0 (U := Unit) (fun _ => Set.univ)
    (fun _ _ _ _ => subset_rfl)
    (fun m n _ x => ∫ u, LRx m n (signal m n u) x ∂π)
    (fun m n ν _ => optAvgPower (randPayoffs R m n α) ν π)
    {((fun _ => m), fun i => i)} (fun q hq => by rw [Set.mem_singleton_iff.1 hq]; exact tendsto_id)
    (fun q hq ε hε => by
      obtain rfl := Set.mem_singleton_iff.1 hq
      filter_upwards [H.small K hK] with i hi u _
      have hi' : ∀ u ∈ K, |signal m i u| < 1 := hi
      refine ⟨fun ω => ?_, fun ν hν => ?_⟩
      · refine integral_nonneg_of_ae ?_
        filter_upwards [ae_mem_of_strengthLaw hπ] with v hv
        have := LR_nonneg (hi' v hv) ω
        rw [LR_x] at this
        exact this
      · refine csSup_le ((rand_nonempty hα0).image _) ?_
        rintro _ ⟨f, hf, rfl⟩
        exact avg_unit hν hi' hπ hf.1)
    (fun q hq ν hν ε hε => by
      obtain rfl := Set.mem_singleton_iff.1 hq
      obtain ⟨Ω, mΩ, P, _, B, A, hW⟩ := exists_brownianPair.{0} (2 ^ m)
      obtain ⟨b, -, hb⟩ := exists_amp_ae (D := 2 ^ m) hK
      obtain ⟨F, hF, hF1⟩ := (value_spec hW hα' (hb π hπ) (ratio ν)).1
      obtain ⟨y, hy, hy2⟩ := avg_down H hR hcard hα' hν hW hK hpos hF (half_pos hε)
      refine ⟨y, hy, fun νs hlaw hlim => ?_⟩
      filter_upwards [hy2 _ (fun _ => measurable_id) (unif_id K) νs hlaw hlim,
        avg_up H hR hcard hα' hν hW hK hpos (fun _ => measurable_id) (unif_id K) hlaw hlim
          (half_pos hε)] with i i1 i2 u _
      have a1 := i1 π hπ
      have a2 : optAvgPower (randPayoffs R m i α) (νs i) π ≤
          brownianValue P B A (ratio ν) α π + ε / 2 := by
        refine csSup_le ((rand_nonempty hα0).image _) ?_
        rintro _ ⟨f, hf, rfl⟩
        have := i2 π hπ f hf
        rw [Measure.map_id] at this
        exact this
      rw [Measure.map_id, hF1] at a1
      have a3 : avgPower (m := m) (n := i) (νs i) π (tradePayoff α (y i)) =
          E0 (νs i) fun ω : Rec R m i =>
            (∫ u, LRx m i (signal m i u) (sig ω) ∂π) * tradePayoff α (y i) ω := avg_eq hK hπ _
      have a4 : brownianValue P B A (ratio ν) α π - ε / 2 ≤
          avgPower (m := m) (n := i) (νs i) π (tradePayoff α (y i)) := a1
      change optAvgPower (randPayoffs R m i α) (νs i) π - ε ≤ E0 (νs i) fun ω : Rec R m i =>
        (∫ u, LRx m i (signal m i u) (sig ω) ∂π) * tradePayoff α (y i) ω
      rw [← a3]
      linarith)
  refine ⟨fun n => Y m n, fun n => hY m n, fun ν hν ε hε => ?_⟩
  filter_upwards [hY2 _ (Set.mem_singleton _) ν hν ε hε] with n hn
  rw [avg_eq hK hπ]
  exact hn () (Set.mem_univ _)

/-- **Attainment at fixed memory without knowing the magnitude law.** Fix `m ≥ 1` and a nonempty
compact set `K` of positive strengths.

First part. There is one family of admissible stakes, chosen from `R`, `α`, `m`, `n`, `K` alone,
whose worst loss over `K` converges to the optimal limit `Δ(K)` for every full-support law `ν`.

Second part. For each Borel probability `π` on `K` there is one family of admissible stakes, chosen
from `R`, `α`, `m`, `n`, `π` alone, whose average power converges to the optimal limit `V(π)` for
every full-support law `ν`.

The same families work when each strength `u ∈ K` is replaced by `s n u`, for any Borel maps `s n`
converging to the identity uniformly on `K`. The choice `s n = id` gives the unperturbed statement.
-/
theorem fixed_memory_attainment.{u} (R : Finset ℝ) (hR : ∀ r ∈ R, 0 < r) (hcard : 2 ≤ R.card)
    (α : ℝ) (hα : 0 < α ∧ α < 1) (K : Set ℝ) (hK : IsCompact K) (hpos : ∀ u ∈ K, 0 < u)
    (hne : K.Nonempty) (m : ℕ) (hm : 1 ≤ m) :
    (∃ y : (n : ℕ) → Fin n → Rec R m n → ℝ, (∀ n, Adm α (y n)) ∧
      ∀ ν : {r // r ∈ R} → ℝ, FullLaw ν →
      ∀ s : ℕ → ℝ → ℝ, (∀ n, Measurable (s n)) → TendstoUniformlyOn s id atTop K →
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (B A : Fin (2 ^ m) → ℝ≥0 → Ω → ℝ), IsBrownianFamily (Sum.elim B A) P →
        Tendsto (fun n => worstLoss α ν (s n '' K) (tradePayoff α (y n))) atTop
          (𝓝 (brownianLoss P B A (ratio ν) α K))) ∧
    ∀ π : Measure ℝ, IsStrengthLaw K π →
      ∃ y : (n : ℕ) → Fin n → Rec R m n → ℝ, (∀ n, Adm α (y n)) ∧
        ∀ ν : {r // r ∈ R} → ℝ, FullLaw ν →
        ∀ s : ℕ → ℝ → ℝ, (∀ n, Measurable (s n)) → TendstoUniformlyOn s id atTop K →
        ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
          (B A : Fin (2 ^ m) → ℝ≥0 → Ω → ℝ), IsBrownianFamily (Sum.elim B A) P →
          Tendsto (fun n => avgPower ν (π.map (s n)) (tradePayoff α (y n))) atTop
            (𝓝 (brownianValue P B A (ratio ν) α π)) := by
  have hα' : 0 ≤ α ∧ α ≤ 1 := ⟨hα.1.le, hα.2.le⟩
  have H := fixed_approx m R
  constructor
  · obtain ⟨y, hy, hy2⟩ := attain_loss R hR hcard α hα K hK hpos hne m
    refine ⟨y, hy, fun ν hν s hsm hs Ω _ P _ B A hW => ?_⟩
    have hlaw : ∀ _ : ℕ, IsLaw ν := fun _ => hν.isLaw
    have hlim : ∀ r, Tendsto (fun _ : ℕ => ν r) atTop (𝓝 (ν r)) := fun r => tendsto_const_nhds
    simp only [Metric.tendsto_nhds, Real.dist_eq]
    intro ε hε
    have h6 : 0 < ε / 6 := by positivity
    filter_upwards [hy2 ν hν (ε / 6) h6,
      opt_close H hR hcard hα' hν hW hK hpos hsm hs hlaw hlim h6,
      opt_close H hR hcard hα' hν hW hK hpos (fun _ => measurable_id) (unif_id K) hlaw hlim h6,
      min_close H hR hcard hα' hν hW hK hpos hne (fun _ => measurable_id) (unif_id K) hlaw hlim h6,
      loss_lower H hR hcard hα' hν hW hK hpos hne hsm hs hlaw hlim h6,
      H.move_power hR hcard hK hpos hs h6] with n i1 i2 i3 i4 i5 i6
    have a1 := i5 _ (trade_sub_rand R _ _ α ⟨y n, hy n, rfl⟩)
    have a4 := (abs_le.1 (i4 _ (trade_sub_rand R _ _ α) subset_rfl)).2
    rw [Set.image_id] at a4
    change minLoss (randPayoffs R m n α) α ν K - _ ≤ _ at a4
    have a2 : worstLoss α ν (s n '' K) (tradePayoff α (y n)) ≤
        brownianLoss P B A (ratio ν) α K + 5 * (ε / 6) := by
      refine worst_le (hne.image _) ?_
      rintro _ ⟨u, hu, rfl⟩
      have b1 := i1 u hu
      have b2 : optPower (randPayoffs R m n α) (signal m n (s n u)) ν - _ ≤ ε / 6 :=
        (abs_le.1 (i2 u hu)).2
      have b3 : -(ε / 6) ≤ optPower (randPayoffs R m n α) (signal m n u) ν - _ :=
        (abs_le.1 (i3 u hu)).1
      have b4 : -(ε / 6) ≤ power (signal m n (s n u)) ν (tradePayoff α (y n)) -
          power (signal m n u) ν (tradePayoff α (y n)) :=
        (abs_le.1 (i6 ν hν.isLaw u hu _ (trade_unit α (y n)))).1
      linarith
    change _ - ε / 6 ≤ worstLoss α ν (s n '' K) (tradePayoff α (y n)) at a1
    rw [abs_lt]
    constructor <;> linarith
  · intro π hπ
    have hP := hπ.1
    obtain ⟨y, hy, hy2⟩ := attain_avg R hR hcard α hα K hK hpos m π hπ
    refine ⟨y, hy, fun ν hν s hsm hs Ω _ P _ B A hW => ?_⟩
    have hlaw : ∀ _ : ℕ, IsLaw ν := fun _ => hν.isLaw
    have hlim : ∀ r, Tendsto (fun _ : ℕ => ν r) atTop (𝓝 (ν r)) := fun r => tendsto_const_nhds
    simp only [Metric.tendsto_nhds, Real.dist_eq]
    intro ε hε
    have h6 : 0 < ε / 6 := by positivity
    filter_upwards [hy2 ν hν (ε / 6) h6,
      avg_limit H hR hcard hα' hν hW hK hpos (fun _ => measurable_id) (unif_id K) hlaw hlim h6,
      avg_up H hR hcard hα' hν hW hK hpos hsm hs hlaw hlim h6,
      H.move_power hR hcard hK hpos hs h6, H.small K hK,
      H.moved hR hcard hK hpos hs one_pos] with n i1 i2 i3 i4 i5 i6
    have a1 := i3 π hπ _ (trade_sub_rand R _ _ α ⟨y n, hy n, rfl⟩)
    change avgPower (m := m) (n := n) ν (π.map (s n)) (tradePayoff α (y n)) ≤ _ at a1
    obtain ⟨b1, f, hf, b2⟩ := i2 π hπ
    rw [Measure.map_id] at b1 b2
    have b3 : avgPower (m := m) (n := n) ν π f ≤ optAvgPower (randPayoffs R m n α) ν π :=
      le_csSup ⟨_, by rintro _ ⟨g, hg, rfl⟩; exact b1 g hg⟩ ⟨f, trade_sub_rand R _ _ α hf, rfl⟩
    change _ ≤ avgPower (m := m) (n := n) ν π f at b2
    have b4 : avgPower ν π (tradePayoff α (y n)) - ε / 6 ≤
        avgPower ν (π.map (s n)) (tradePayoff α (y n)) := by
      have hc := continuous_power (m := m) (n := n) ν (tradePayoff α (y n))
      have c1 : Integrable (fun u => power (signal m n u) ν (tradePayoff α (y n))) π :=
        law_integrable hπ hc.measurable (C := 1) fun u hu => by
          have : 0 ≤ power (signal m n u) ν (tradePayoff α (y n)) ∧
              power (signal m n u) ν (tradePayoff α (y n)) ≤ 1 :=
            power_unit hν.isLaw (i5 u hu) (trade_unit α (y n))
          rw [abs_of_nonneg this.1]; exact this.2
      have c2 : Integrable (fun u => power (signal m n (s n u)) ν (tradePayoff α (y n))) π :=
        law_integrable hπ (hc.measurable.comp (hsm n)) (C := 1) fun u hu => by
          have : 0 ≤ power (signal m n (s n u)) ν (tradePayoff α (y n)) ∧
              power (signal m n (s n u)) ν (tradePayoff α (y n)) ≤ 1 :=
            power_unit hν.isLaw (i6 ν hν.isLaw u hu).1 (trade_unit α (y n))
          rw [abs_of_nonneg this.1]; exact this.2
      rw [avg_map _ _ (hsm n), ← law_const hπ (ε / 6)]
      unfold avgPower
      rw [← integral_sub c1 (integrable_const _)]
      refine law_mono hπ (c1.sub (integrable_const _)) c2 fun u hu => ?_
      have : -(ε / 6) ≤ power (signal m n (s n u)) ν (tradePayoff α (y n)) -
          power (signal m n u) ν (tradePayoff α (y n)) :=
        (abs_le.1 (i4 ν hν.isLaw u hu _ (trade_unit α (y n)))).1
      change power (signal m n u) ν (tradePayoff α (y n)) - ε / 6 ≤
        power (signal m n (s n u)) ν (tradePayoff α (y n))
      linarith
    have a5 : optAvgPower (randPayoffs R m n α) ν π - ε / 6 ≤
        avgPower ν π (tradePayoff α (y n)) := i1
    rw [abs_lt]
    constructor <;> linarith

end MartingalePowerUnknownTickSizesSynthesis
