/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module


public import MartingalePowerUnknownTickSizesSynthesis.FixedLR
public import MartingalePowerUnknownTickSizesSynthesis.GrowValue

/-!
# Power along a grid, uniformly in the strength

`Approx R G ℓ` collects what the two regimes share: a grid, a limiting weight, and the closeness of
the likelihood ratio to that weight.
-/

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace MartingalePowerUnknownTickSizesSynthesis

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators Classical NNReal ENNReal

section finite
variable {R : Finset ℝ} {m n : ℕ} {ν : {r // r ∈ R} → ℝ}

theorem LR_nonneg {θ : ℝ} (h : |θ| < 1) (ω : Rec R m n) : 0 ≤ LR θ ω := by
  rw [LR_eq h]
  exact mul_nonneg (by positivity) (Finset.prod_nonneg fun _ _ => (Real.cosh_pos _).le)

theorem power_unit (hν : IsLaw ν) {θ : ℝ} (h : |θ| < 1) {f : Rec R m n → ℝ}
    (hf : ∀ ω, 0 ≤ f ω ∧ f ω ≤ 1) : 0 ≤ power θ ν f ∧ power θ ν f ≤ 1 := by
  rw [power_eq]
  constructor
  · exact E0_nonneg hν fun ω => mul_nonneg (LR_nonneg h ω) (hf ω).1
  · rw [← E0_LR (R := R) (m := m) (n := n) hν θ]
    exact E0_mono hν fun ω => mul_le_of_le_one_right (LR_nonneg h ω) (hf ω).2

theorem mul_close (hν : IsLaw ν) {X Y f : Rec R m n → ℝ} (hf : ∀ ω, 0 ≤ f ω ∧ f ω ≤ 1) :
    |E0 ν (fun ω => X ω * f ω) - E0 ν (fun ω => Y ω * f ω)| ≤ E0 ν fun ω => |X ω - Y ω| := by
  rw [← E0_sub]
  refine (E0_abs_le hν _).trans (E0_mono hν fun ω => ?_)
  rw [← sub_mul, abs_mul, abs_of_nonneg (hf ω).1]
  exact mul_le_of_le_one_right (abs_nonneg _) (hf ω).2

theorem trade_unit (α : ℝ) (y : Fin n → Rec R m n → ℝ) (ω : Rec R m n) :
    0 ≤ tradePayoff α y ω ∧ tradePayoff α y ω ≤ 1 := by
  unfold tradePayoff; split_ifs <;> norm_num

theorem adm_zero {α : ℝ} (hα : 0 ≤ α) : Adm (R := R) (m := m) (n := n) α fun _ _ => 0 :=
  ⟨fun _ _ _ _ => rfl, fun k _ ω => by simp [capital, hα]⟩

end finite

/-- A supremum of a functional over a class is close to a number that nearly bounds it and is
nearly reached. -/
theorem sSup_close {β : Type*} {𝒜 : Set β} {p : β → ℝ} {V ε : ℝ} (h1 : ∀ f ∈ 𝒜, p f ≤ V + ε)
    (h2 : ∃ f ∈ 𝒜, V - ε ≤ p f) : |sSup (p '' 𝒜) - V| ≤ ε := by
  obtain ⟨f, hf, hf2⟩ := h2
  have a1 : sSup (p '' 𝒜) ≤ V + ε := csSup_le ⟨_, f, hf, rfl⟩ (by rintro _ ⟨g, hg, rfl⟩; exact h1 g hg)
  have a2 : p f ≤ sSup (p '' 𝒜) := le_csSup ⟨V + ε, by rintro _ ⟨g, hg, rfl⟩; exact h1 g hg⟩ ⟨f, hf, rfl⟩
  rw [abs_le]; constructor <;> linarith

/-- The evidence of a grid is a function of the signs. -/
theorem Zd_sig {D : ℕ} {R : Finset ℝ} (G : Grid D) (i : ℕ) : ∃ g : (ℕ → Bool) → Fin D → ℝ,
    ∀ ω : Rec R (G.m i) (G.n i), Zd G i ω = g (sig ω) := by
  refine ⟨fun x j => ∑ t ∈ Finset.range (G.n i), G.c i j t x * mS (G.m i) t x, fun ω => ?_⟩
  funext j
  refine Finset.sum_congr rfl fun t ht => ?_
  have ht' : t < G.n i := Finset.mem_range.1 ht
  have : atk (fun _ _ e => sgn e.2) t ω = mS (G.m i) t (sig ω) := by
    unfold atk
    rw [dite_eq_left ht']
    exact (mS_sig ω ⟨t, ht'⟩).symm
  rw [this]

/-- The likelihood ratio is a function of the signs. -/
theorem LR_sig {R : Finset ℝ} (m n : ℕ) (θ : ℝ) : ∃ g : (ℕ → Bool) → ℝ,
    ∀ ω : Rec R m n, LR θ ω = g (sig ω) :=
  ⟨fun x => (1 / 2) ^ (2 ^ m) * ∑ H : (Fin m → Bool) → Bool, ∏ t : Fin n,
    (1 + θ * sgn (H (wd m x t)) * mS m t x), fun ω => by
      unfold LR
      congr 1
      refine Finset.sum_congr rfl fun H _ => Finset.prod_congr rfl fun t _ => ?_
      rw [mS_sig]; rfl⟩

/-- The common hypotheses of the two regimes. -/
structure Approx {D : ℕ} (R : Finset ℝ) (G : Grid D) (ℓ : ℝ → (Fin D → ℝ) → ℝ) : Prop where
  ok : G.OK R
  wgt : ∀ K : Set ℝ, IsCompact K → Wgt K ℓ
  lr : ∀ K : Set ℝ, IsCompact K → (∀ u ∈ K, 0 < u) → ∀ η > 0, ∀ᶠ i in atTop,
    ∀ ν : {r // r ∈ R} → ℝ, IsLaw ν → ∀ u ∈ K,
      E0 ν (fun ω : Rec R (G.m i) (G.n i) => |LR (signal (G.m i) (G.n i) u) ω - ℓ u (Zd G i ω)|) ≤ η
  small : ∀ K : Set ℝ, IsCompact K → ∀ᶠ i in atTop, ∀ u ∈ K, |signal (G.m i) (G.n i) u| < 1

theorem signal_small {ms ns : ℕ → ℕ} (h : Tendsto (fun i => pairs (ms i) (ns i)) atTop atTop)
    {K : Set ℝ} (hK : IsCompact K) : ∀ᶠ i in atTop, ∀ u ∈ K, |signal (ms i) (ns i) u| < 1 := by
  obtain ⟨b, hb⟩ := hK.isBounded.exists_norm_le
  have h1 := (Real.tendsto_sqrt_atTop.comp h).eventually_gt_atTop (max b 0)
  filter_upwards [h1] with i hi u hu
  have h2 : u ≤ max b 0 := (le_abs_self u).trans ((hb u hu).trans (le_max_left _ _))
  have h3 : 0 < √(pairs (ms i) (ns i)) := (le_max_right _ _).trans_lt hi
  rw [signal, abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_lt' one_pos, one_pow, div_lt_one h3]
  exact h2.trans_lt hi

theorem grow_approx {ms ns : ℕ → ℕ} (h : Reg ms ns) {R : Finset ℝ} (hR : ∀ r ∈ R, 0 < r)
    (hcard : 2 ≤ R.card) : Approx R (gG ms ns) gℓ where
  ok := gG_ok h R
  wgt K hK := gℓ_wgt hK
  lr K hK hpos η hη := grow_LR h hR hcard hK hpos hη
  small K hK := signal_small h.h_top hK

theorem pairs_top (m : ℕ) : Tendsto (fun n => pairs m n) atTop atTop := by
  have h1 : Tendsto (fun n : ℕ => (n : ℝ) * (1 / (2 * 2 ^ m))) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity)
  refine tendsto_atTop_mono' _ ?_ h1
  filter_upwards [eventually_ge_atTop 2] with n hn
  have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  rw [pairs, div_eq_mul_one_div (n * ((n : ℝ) - 1))]
  gcongr
  nlinarith

theorem fixed_approx (m : ℕ) (R : Finset ℝ) : Approx R (fG m) (lik (D := 2 ^ m)) where
  ok := fG_ok m R
  wgt K hK := lik_wgt hK
  lr K hK hpos η hη := fixed_LR m R hK hpos hη
  small K hK := signal_small (ms := fun _ => m) (ns := fun i => i) (pairs_top m) hK

section unif

variable {D : ℕ} {R : Finset ℝ} {G : Grid D} {ℓ : ℝ → (Fin D → ℝ) → ℝ}

/-- The likelihood ratio at moved strengths. -/
theorem Approx.moved (H : Approx R G ℓ) (hR : ∀ r ∈ R, 0 < r) (hcard : 2 ≤ R.card) {K : Set ℝ}
    (hK : IsCompact K) (hpos : ∀ u ∈ K, 0 < u) {s : ℕ → ℝ → ℝ} (hs : TendstoUniformlyOn s id atTop K)
    {η : ℝ} (hη : 0 < η) : ∀ᶠ i in atTop, ∀ ν : {r // r ∈ R} → ℝ, IsLaw ν → ∀ u ∈ K,
      |signal (G.m i) (G.n i) (s i u)| < 1 ∧
      E0 ν (fun ω : Rec R (G.m i) (G.n i) =>
        |LR (signal (G.m i) (G.n i) (s i u)) ω - ℓ u (Zd G i ω)|) ≤ η := by
  obtain ⟨ν₀, hν₀⟩ := exists_fullLaw hcard
  obtain ⟨Ω, mΩ, P, _, B, A, hW⟩ := exists_brownianPair.{0} D
  obtain ⟨r, hr, hrK⟩ := hK.exists_cthickening_subset_open isOpen_Ioi
    (show K ⊆ Set.Ioi 0 from fun u hu => hpos u hu)
  set K' := Metric.cthickening r K with hK'
  have hKc : IsCompact K' := hK.cthickening
  have hKK : K ⊆ K' := Metric.self_subset_cthickening _
  obtain ⟨δ, hδ, heq⟩ := weight_equi H.ok hR hcard hν₀ hW hKc (H.wgt K' hKc) (ε := η / 2)
    (by positivity)
  have e1 := heq (fun _ => ν₀) (fun _ => hν₀.isLaw) fun r => tendsto_const_nhds
  have e2 := H.lr K' hKc (fun u hu => hrK hu) (η / 2) (by positivity)
  have e3 := H.small K' hKc
  have e4 := (Metric.tendstoUniformlyOn_iff.1 hs) (min δ r) (lt_min hδ hr)
  filter_upwards [e1, e2, e3, e4] with i i1 i2 i3 i4 ν hν u hu
  have hd := i4 u hu
  rw [id, Real.dist_eq] at hd
  have hsK : s i u ∈ K' := by
    refine Metric.mem_cthickening_of_dist_le (s i u) u r K hu ?_
    rw [Real.dist_eq, abs_sub_comm]; exact (hd.trans_le (min_le_right _ _)).le
  refine ⟨i3 _ hsK, ?_⟩
  have j1 := i1 (s i u) hsK u (hKK hu) (by
    rw [abs_sub_comm]; exact (hd.trans_le (min_le_left _ _)).le)
  obtain ⟨g, hg⟩ := Zd_sig (R := R) G i
  have j2 : E0 ν (fun ω : Rec R (G.m i) (G.n i) => |ℓ (s i u) (Zd G i ω) - ℓ u (Zd G i ω)|) ≤ η / 2 := by
    refine le_trans (le_of_eq ?_) j1
    simp only [hg]
    exact E0_sig_eq hν hν₀.isLaw fun x => |ℓ (s i u) (g x) - ℓ u (g x)|
  have j3 := i2 ν hν _ hsK
  have j4 : E0 ν (fun ω : Rec R (G.m i) (G.n i) =>
      |LR (signal (G.m i) (G.n i) (s i u)) ω - ℓ u (Zd G i ω)|) ≤
      E0 ν (fun ω : Rec R (G.m i) (G.n i) =>
        |LR (signal (G.m i) (G.n i) (s i u)) ω - ℓ (s i u) (Zd G i ω)|) +
      E0 ν (fun ω : Rec R (G.m i) (G.n i) => |ℓ (s i u) (Zd G i ω) - ℓ u (Zd G i ω)|) := by
    rw [← E0_add]
    exact E0_mono hν fun ω => abs_sub_le _ _ _
  linarith

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {B A : Fin D → ℝ≥0 → Ω → ℝ}

/-- The upper bound, uniformly over a compact set of strengths. -/
theorem Approx.up (H : Approx R G ℓ) (hR : ∀ r ∈ R, 0 < r) (hcard : 2 ≤ R.card) {α : ℝ}
    (hα : 0 ≤ α ∧ α ≤ 1) {ν : {r // r ∈ R} → ℝ} (hν : FullLaw ν)
    (h : IsBrownianFamily (Sum.elim B A) P) {K : Set ℝ} (hK : IsCompact K) (hpos : ∀ u ∈ K, 0 < u)
    {V : ℝ → ℝ} (hVc : ContinuousOn V K)
    (hV : ∀ u ∈ K, IsGLB (dualSet P B A α fun ω => ℓ u (evid B A (ratio ν) 1 ω)) (V u))
    {s : ℕ → ℝ → ℝ} (hs : TendstoUniformlyOn s id atTop K)
    {νs : ℕ → {r // r ∈ R} → ℝ} (hlaw : ∀ i, IsLaw (νs i))
    (hlim : ∀ r, Tendsto (fun i => νs i r) atTop (𝓝 (ν r))) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in atTop, ∀ u ∈ K, ∀ f ∈ randPayoffs R (G.m i) (G.n i) α,
      power (signal (G.m i) (G.n i) (s i u)) (νs i) f ≤ V u + ε := by
  obtain ⟨δ, hδ, heq⟩ := weight_equi H.ok hR hcard hν h hK (H.wgt K hK) (ε := ε / 4) (by positivity)
  obtain ⟨δ', hδ', hVu⟩ := Metric.uniformContinuousOn_iff.1
    (hK.uniformContinuousOn_of_continuous hVc) (ε / 4) (by positivity)
  obtain ⟨t, htK, htf, hcov⟩ := finite_cover_balls_of_compact hK (lt_min hδ hδ')
  have e1 : ∀ v ∈ t, ∀ᶠ i in atTop, ∀ f ∈ randPayoffs R (G.m i) (G.n i) α,
      E0 (νs i) (fun ω => ℓ v (Zd G i ω) * f ω) ≤ V v + ε / 4 := fun v hv =>
    transfer_up H.ok hR hcard hα hν h (H.wgt {v} isCompact_singleton) (hV v (htK hv)) hlaw hlim
      (by positivity)
  have e1' := (htf.eventually_all (l := atTop) (p := fun v i => ∀ f ∈ randPayoffs R (G.m i) (G.n i) α,
      E0 (νs i) (fun ω => ℓ v (Zd G i ω) * f ω) ≤ V v + ε / 4)).2 e1
  filter_upwards [e1', heq νs hlaw hlim, H.moved hR hcard hK hpos hs (η := ε / 4) (by positivity)]
    with i i1 i2 i3 u hu f hf
  obtain ⟨v, hv, huv⟩ := Set.mem_iUnion₂.1 (hcov hu)
  have huv' : dist u v < min δ δ' := huv
  have a1 := i1 v hv f hf
  have a2 := (le_abs_self _).trans (mul_close (hlaw i) (X := fun ω => ℓ u (Zd G i ω))
    (Y := fun ω => ℓ v (Zd G i ω)) hf.1)
  have a3 := i2 u hu v (htK hv) (by rw [← Real.dist_eq]; exact (huv'.trans_le (min_le_left _ _)).le)
  have a4 := (le_abs_self _).trans (mul_close (hlaw i)
    (X := fun ω => LR (signal (G.m i) (G.n i) (s i u)) ω) (Y := fun ω => ℓ u (Zd G i ω)) hf.1)
  have a5 := (i3 (νs i) (hlaw i) u hu).2
  have a6 := hVu v (htK hv) u hu (by rw [dist_comm]; exact huv'.trans_le (min_le_right _ _))
  rw [Real.dist_eq] at a6
  have a7 := le_abs_self (V v - V u)
  rw [power_eq]
  linarith

/-- The lower bound: for each `ε > 0` one family of rules has power eventually at least the weighted
mean of the Brownian payoff minus `ε`, uniformly over `K`, along all moved strengths and moved
magnitude laws. -/
theorem Approx.down (H : Approx R G ℓ) (hR : ∀ r ∈ R, 0 < r) (hcard : 2 ≤ R.card) {α : ℝ}
    (hα : 0 ≤ α ∧ α ≤ 1) {ν : {r // r ∈ R} → ℝ} (hν : FullLaw ν)
    (h : IsBrownianFamily (Sum.elim B A) P) {K : Set ℝ} (hK : IsCompact K) (hpos : ∀ u ∈ K, 0 < u)
    {F : Ω → ℝ} (hF : IsBrownianPayoff P B A α F) {ε : ℝ} (hε : 0 < ε) :
    ∃ y : (i : ℕ) → Fin (G.n i) → Rec R (G.m i) (G.n i) → ℝ, (∀ i, Good α (G.k₀ i) (y i)) ∧
      ∀ s : ℕ → ℝ → ℝ, TendstoUniformlyOn s id atTop K →
      ∀ νs : ℕ → {r // r ∈ R} → ℝ, (∀ i, IsLaw (νs i)) →
        (∀ r, Tendsto (fun i => νs i r) atTop (𝓝 (ν r))) → ∀ᶠ i in atTop, ∀ u ∈ K,
          ∫ ω, F ω * ℓ u (evid B A (ratio ν) 1 ω) ∂P - ε ≤
            power (signal (G.m i) (G.n i) (s i u)) (νs i) (tradePayoff α (y i)) := by
  obtain ⟨y, hy, hy2⟩ := transfer_down H.ok hR hcard hα hν h hK (H.wgt K hK) hF (half_pos hε)
  refine ⟨y, hy, fun s hs νs hlaw hlim => ?_⟩
  filter_upwards [hy2 νs hlaw hlim, H.moved hR hcard hK hpos hs (half_pos hε)] with i i1 i2 u hu
  have a1 := i1 u hu
  have a4 := (abs_le.1 (mul_close (hlaw i)
    (X := fun ω => LR (signal (G.m i) (G.n i) (s i u)) ω) (Y := fun ω => ℓ u (Zd G i ω))
    (trade_unit α (y i)))).1
  have a5 := (i2 (νs i) (hlaw i) u hu).2
  rw [power_eq]
  linarith

end unif

end MartingalePowerUnknownTickSizesSynthesis
