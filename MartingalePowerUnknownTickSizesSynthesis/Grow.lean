/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module


public import MartingalePowerUnknownTickSizesSynthesis.Learn
public import MartingalePowerUnknownTickSizesSynthesis.Normal

/-!
# Growing memory: one rule for every strength and every magnitude law
-/

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace MartingalePowerUnknownTickSizesSynthesis

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators Classical NNReal ENNReal

theorem unif_id (K : Set ℝ) : TendstoUniformlyOn (fun _ : ℕ => (id : ℝ → ℝ)) id atTop K := by
  rw [Metric.tendstoUniformlyOn_iff]
  exact fun ε hε => Eventually.of_forall fun _ u _ => by rw [dist_self]; exact hε

/-- The likelihood ratio as a function of a sign sequence. -/
def LRx (m n : ℕ) (θ : ℝ) (x : ℕ → Bool) : ℝ :=
  (1 / 2) ^ (2 ^ m) * ∑ H : (Fin m → Bool) → Bool, ∏ t : Fin n,
    (1 + θ * sgn (H (wd m x t)) * mS m t x)

theorem LR_x {R : Finset ℝ} {m n : ℕ} (θ : ℝ) (ω : Rec R m n) : LR θ ω = LRx m n θ (sig ω) := by
  unfold LR LRx
  congr 1
  refine Finset.sum_congr rfl fun H _ => Finset.prod_congr rfl fun t _ => ?_
  rw [mS_sig]; rfl

section finite
variable {R : Finset ℝ} {m n : ℕ} {ν : {r // r ∈ R} → ℝ} {α : ℝ}

theorem trade_nonempty (hα : 0 ≤ α) : (tradePayoffs R m n α).Nonempty := ⟨_, _, adm_zero hα, rfl⟩

theorem opt_unit (hα : 0 ≤ α) (hν : IsLaw ν) {θ : ℝ} (h : |θ| < 1) {𝒜 : Set (Rec R m n → ℝ)}
    (h𝒜 : 𝒜 ⊆ randPayoffs R m n α) (hne : 𝒜.Nonempty) :
    (∀ f ∈ 𝒜, power θ ν f ≤ optPower 𝒜 θ ν) ∧ 0 ≤ optPower 𝒜 θ ν ∧ optPower 𝒜 θ ν ≤ 1 := by
  have hbd : ∀ x ∈ power θ ν '' 𝒜, x ≤ 1 := by
    rintro _ ⟨g, hg, rfl⟩; exact (power_unit hν h (h𝒜 hg).1).2
  have h1 : ∀ f ∈ 𝒜, power θ ν f ≤ optPower 𝒜 θ ν := fun f hf => le_csSup ⟨1, hbd⟩ ⟨f, hf, rfl⟩
  obtain ⟨f, hf⟩ := hne
  exact ⟨h1, (power_unit hν h (h𝒜 hf).1).1.trans (h1 f hf), csSup_le ⟨_, f, hf, rfl⟩ hbd⟩

end finite

section general
variable {D : ℕ} {R : Finset ℝ} {G : Grid D} {ℓ : ℝ → (Fin D → ℝ) → ℝ}

/-- Moving the strengths slightly moves every power slightly. -/
theorem Approx.move_power (H : Approx R G ℓ) (hR : ∀ r ∈ R, 0 < r) (hcard : 2 ≤ R.card) {K : Set ℝ}
    (hK : IsCompact K) (hpos : ∀ u ∈ K, 0 < u) {s : ℕ → ℝ → ℝ} (hs : TendstoUniformlyOn s id atTop K)
    {η : ℝ} (hη : 0 < η) : ∀ᶠ i in atTop, ∀ ν : {r // r ∈ R} → ℝ, IsLaw ν → ∀ u ∈ K,
      ∀ f : Rec R (G.m i) (G.n i) → ℝ, (∀ ω, 0 ≤ f ω ∧ f ω ≤ 1) →
        |power (signal (G.m i) (G.n i) (s i u)) ν f - power (signal (G.m i) (G.n i) u) ν f| ≤ η := by
  filter_upwards [H.moved hR hcard hK hpos hs (half_pos hη),
    H.moved hR hcard hK hpos (unif_id K) (half_pos hη)] with i i1 i2 ν hν u hu f hf
  have a1 := (mul_close hν (X := fun ω => LR (signal (G.m i) (G.n i) (s i u)) ω)
    (Y := fun ω => ℓ u (Zd G i ω)) hf).trans (i1 ν hν u hu).2
  have a2 := (mul_close hν (X := fun ω => LR (signal (G.m i) (G.n i) u) ω)
    (Y := fun ω => ℓ u (Zd G i ω)) hf).trans (i2 ν hν u hu).2
  rw [power_eq, power_eq]
  have a3 := abs_sub_le (E0 ν fun ω : Rec R (G.m i) (G.n i) =>
    LR (signal (G.m i) (G.n i) (s i u)) ω * f ω)
    (E0 ν fun ω : Rec R (G.m i) (G.n i) => ℓ u (Zd G i ω) * f ω)
    (E0 ν fun ω : Rec R (G.m i) (G.n i) => LR (signal (G.m i) (G.n i) u) ω * f ω)
  rw [abs_sub_comm (E0 ν fun ω : Rec R (G.m i) (G.n i) => ℓ u (Zd G i ω) * f ω)] at a3
  linarith

end general

variable {R : Finset ℝ} {ms ns : ℕ → ℕ} {α : ℝ}

/-- The limiting power with growing memory. -/
def gV (α ρ u : ℝ) : ℝ := Phi (PhiInv α + ρ * u)

theorem gV_cont (α ρ : ℝ) : Continuous (gV α ρ) := by
  unfold gV; exact Phi_continuous.comp (by fun_prop)

/-- The best powers with growing memory, for moved strengths and moved laws. -/
theorem grow_opt (h : Reg ms ns) (hR : ∀ r ∈ R, 0 < r) (hcard : 2 ≤ R.card) (hα : 0 < α ∧ α < 1)
    {ν : {r // r ∈ R} → ℝ} (hν : FullLaw ν) {K : Set ℝ} (hK : IsCompact K) (hpos : ∀ u ∈ K, 0 < u)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ y : (i : ℕ) → Fin (ns i) → Rec R (ms i) (ns i) → ℝ, (∀ i, Good α (kk (ns i)) (y i)) ∧
      ∀ s : ℕ → ℝ → ℝ, TendstoUniformlyOn s id atTop K →
      ∀ νs : ℕ → {r // r ∈ R} → ℝ, (∀ i, IsLaw (νs i)) →
        (∀ r, Tendsto (fun i => νs i r) atTop (𝓝 (ν r))) → ∀ᶠ i in atTop, ∀ u ∈ K,
          gV α (ratio ν) u - ε ≤ power (signal (ms i) (ns i) (s i u)) (νs i) (tradePayoff α (y i)) ∧
          ∀ f ∈ randPayoffs R (ms i) (ns i) α,
            power (signal (ms i) (ns i) (s i u)) (νs i) f ≤ gV α (ratio ν) u + ε := by
  obtain ⟨Ω, mΩ, P, _, B, A, hW⟩ := exists_brownianPair.{0} 1
  have hα' : 0 ≤ α ∧ α ≤ 1 := ⟨hα.1.le, hα.2.le⟩
  obtain ⟨v1, v2⟩ := gF_value hW hα (ratio_mem_Ioo R hR hcard ν hν)
  have H := grow_approx h hR hcard
  obtain ⟨y, hy, hy2⟩ := H.down hR hcard hα' hν hW hK hpos (gF_payoff hW hα) hε
  refine ⟨y, hy, fun s hs νs hlaw hlim => ?_⟩
  have hup := H.up hR hcard hα' hν hW hK hpos (V := gV α (ratio ν)) (gV_cont _ _).continuousOn
    (fun u hu => v2 u (hpos u hu)) hs hlaw hlim hε
  filter_upwards [hy2 s hs νs hlaw hlim, hup] with i i1 i2 u hu
  refine ⟨?_, i2 u hu⟩
  have := i1 u hu
  rw [v1] at this
  exact this

/-- **Growing memory.** There is one family of admissible stakes, chosen from `R`, `α`, `m`, `n`
alone, that works for every full-support law `ν`, every strength and every sequence with
`m, n, h → ∞`. Its power, the best trading power and the best randomized power all converge to
`Φ(Φ⁻¹(α) + ρ u)`, uniformly over `u` in each compact set of positive strengths. They also converge
to `Φ(Φ⁻¹(α) + ρ τ)` along any noise means `θ ∈ (0, 1)` with `θ² √h → τ ∈ (0, ∞)`. No condition is
placed on the number of visits to a word. -/
theorem growing_memory_power (R : Finset ℝ) (hR : ∀ r ∈ R, 0 < r) (hcard : 2 ≤ R.card)
    (α : ℝ) (hα : 0 < α ∧ α < 1) :
    ∃ y : (m n : ℕ) → Fin n → Rec R m n → ℝ, (∀ m n, Adm α (y m n)) ∧
      ∀ ν : {r // r ∈ R} → ℝ, FullLaw ν → ∀ m n : ℕ → ℕ,
        Tendsto m atTop atTop → Tendsto n atTop atTop →
        Tendsto (fun i => pairs (m i) (n i)) atTop atTop →
        (∀ K : Set ℝ, IsCompact K → (∀ u ∈ K, 0 < u) →
          TendstoUniformlyOn (fun i u => power (signal (m i) (n i) u) ν
              (tradePayoff α (y (m i) (n i))))
            (fun u => Phi (PhiInv α + ratio ν * u)) atTop K ∧
          TendstoUniformlyOn (fun i u => optPower (tradePayoffs R (m i) (n i) α)
              (signal (m i) (n i) u) ν)
            (fun u => Phi (PhiInv α + ratio ν * u)) atTop K ∧
          TendstoUniformlyOn (fun i u => optPower (randPayoffs R (m i) (n i) α)
              (signal (m i) (n i) u) ν)
            (fun u => Phi (PhiInv α + ratio ν * u)) atTop K) ∧
        (∀ (θ : ℕ → ℝ) (τ : ℝ), (∀ i, 0 < θ i ∧ θ i < 1) → 0 < τ →
          Tendsto (fun i => θ i ^ 2 * √(pairs (m i) (n i))) atTop (𝓝 τ) →
          Tendsto (fun i => power (θ i) ν (tradePayoff α (y (m i) (n i)))) atTop
            (𝓝 (Phi (PhiInv α + ratio ν * τ))) ∧
          Tendsto (fun i => optPower (tradePayoffs R (m i) (n i) α) (θ i) ν) atTop
            (𝓝 (Phi (PhiInv α + ratio ν * τ))) ∧
          Tendsto (fun i => optPower (randPayoffs R (m i) (n i) α) (θ i) ν) atTop
            (𝓝 (Phi (PhiInv α + ratio ν * τ)))) := by
  have hα0 := hα.1.le
  have hrand : ∀ m n, (randPayoffs R m n α).Nonempty := fun m n =>
    (trade_nonempty hα0).mono (trade_sub_rand R m n α)
  have L1 : ∀ q ∈ {q : (ℕ → ℕ) × (ℕ → ℕ) | Reg q.1 q.2}, ∀ ε > 0, ∀ᶠ i in atTop,
      ∀ u ∈ Set.Icc ε (1 / ε),
        (∀ ω : Rec R (q.1 i) (q.2 i), 0 ≤ LRx (q.1 i) (q.2 i) (signal (q.1 i) (q.2 i) u) (sig ω)) ∧
        ∀ ν : {r // r ∈ R} → ℝ, IsLaw ν →
          optPower (randPayoffs R (q.1 i) (q.2 i) α) (signal (q.1 i) (q.2 i) u) ν ≤ 1 := by
    intro q hq ε hε
    filter_upwards [signal_small hq.h_top (isCompact_Icc (a := ε) (b := 1 / ε))] with i hi u hu
    refine ⟨fun ω => ?_, fun ν hν => (opt_unit hα0 hν (hi u hu) subset_rfl (hrand _ _)).2.2⟩
    rw [← LR_x]; exact LR_nonneg (hi u hu) ω
  have L2 : ∀ q ∈ {q : (ℕ → ℕ) × (ℕ → ℕ) | Reg q.1 q.2}, ∀ ν : {r // r ∈ R} → ℝ, FullLaw ν →
      ∀ ε > 0, ∃ y : (i : ℕ) → Fin (q.2 i) → Rec R (q.1 i) (q.2 i) → ℝ,
        (∀ i, Good α (kk (q.2 i)) (y i)) ∧
        ∀ νs : ℕ → {r // r ∈ R} → ℝ, (∀ i, IsLaw (νs i)) →
          (∀ r, Tendsto (fun i => νs i r) atTop (𝓝 (ν r))) → ∀ᶠ i in atTop,
            ∀ u ∈ Set.Icc ε (1 / ε),
            optPower (randPayoffs R (q.1 i) (q.2 i) α) (signal (q.1 i) (q.2 i) u) (νs i) - ε ≤
              E0 (νs i) fun ω : Rec R (q.1 i) (q.2 i) =>
                LRx (q.1 i) (q.2 i) (signal (q.1 i) (q.2 i) u) (sig ω) * tradePayoff α (y i) ω := by
    intro q hq ν hν ε hε
    have hpos : ∀ u ∈ Set.Icc ε (1 / ε), 0 < u := fun u hu => hε.trans_le hu.1
    obtain ⟨y, hy, hy2⟩ := grow_opt hq hR hcard hα hν isCompact_Icc hpos (half_pos hε)
    refine ⟨y, hy, fun νs hlaw hlim => ?_⟩
    filter_upwards [hy2 _ (unif_id _) νs hlaw hlim] with i i1 u hu
    obtain ⟨a1, a2⟩ := i1 u hu
    simp only [← LR_x, ← power_eq]
    have a3 : optPower (randPayoffs R (q.1 i) (q.2 i) α) (signal (q.1 i) (q.2 i) u) (νs i) ≤
        gV α (ratio ν) u + ε / 2 :=
      csSup_le ((hrand _ _).image _) (by rintro _ ⟨f, hf, rfl⟩; exact a2 f hf)
    change _ ≤ power (signal (q.1 i) (q.2 i) u) (νs i) (tradePayoff α (y i)) at a1
    linarith
  obtain ⟨Y, hY, hY2⟩ := learn (R := R) hα0 (U := ℝ) (fun ε => Set.Icc ε (1 / ε))
    (fun ε ε' h0 hle u hu => ⟨hle.trans hu.1, hu.2.trans (one_div_le_one_div_of_le h0 hle)⟩)
    (fun m n u => LRx m n (signal m n u))
    (fun m n ν u => optPower (randPayoffs R m n α) (signal m n u) ν)
    {q | Reg q.1 q.2} (fun q hq => hq.n_top) L1 L2
  refine ⟨Y, hY, fun ν hν m n hm hn hh => ?_⟩
  have hreg : Reg m n := ⟨hm, hn, hh⟩
  -- the common estimate
  have key : ∀ K : Set ℝ, IsCompact K → (∀ u ∈ K, 0 < u) → ∀ s : ℕ → ℝ → ℝ,
      TendstoUniformlyOn s id atTop K → ∀ ε > 0, ∀ᶠ i in atTop, ∀ u ∈ K,
      |power (signal (m i) (n i) (s i u)) ν (tradePayoff α (Y (m i) (n i))) - gV α (ratio ν) u| ≤ ε ∧
      |optPower (tradePayoffs R (m i) (n i) α) (signal (m i) (n i) (s i u)) ν - gV α (ratio ν) u| ≤ ε ∧
      |optPower (randPayoffs R (m i) (n i) α) (signal (m i) (n i) (s i u)) ν - gV α (ratio ν) u| ≤ ε := by
    intro K hK hpos s hs ε hε
    -- a window that contains `K`
    obtain ⟨η, hη, hηε, hKη⟩ : ∃ η > 0, η ≤ ε / 3 ∧ K ⊆ Set.Icc η (1 / η) := by
      rcases K.eq_empty_or_nonempty with rfl | hne
      · exact ⟨ε / 3, by positivity, le_rfl, Set.empty_subset _⟩
      obtain ⟨a, haK, ha⟩ := hK.exists_isMinOn hne continuousOn_id
      obtain ⟨b, hbK, hb⟩ := hK.exists_isMaxOn hne continuousOn_id
      have ha0 := hpos a haK
      have hb0 := hpos b hbK
      refine ⟨min (ε / 3) (min a (1 / b)), lt_min (by positivity) (lt_min ha0 (by positivity)),
        min_le_left _ _, fun u hu => ⟨?_, ?_⟩⟩
      · exact (min_le_right _ _).trans ((min_le_left _ _).trans (ha hu))
      · refine (hb hu).trans ?_
        rw [id, le_div_iff₀ (lt_min (by positivity) (lt_min ha0 (by positivity)))]
        calc b * min (ε / 3) (min a (1 / b)) ≤ b * (1 / b) := by
              gcongr; exact (min_le_right _ _).trans (min_le_right _ _)
          _ = 1 := by field_simp
    obtain ⟨y, hy, hy2⟩ := grow_opt hreg hR hcard hα hν hK hpos (ε := ε / 6) (by positivity)
    have H := grow_approx hreg hR hcard
    filter_upwards [hY2 (m, n) hreg ν hν η hη, hy2 s hs (fun _ => ν) (fun _ => hν.isLaw)
      (fun r => tendsto_const_nhds), hy2 _ (unif_id K) (fun _ => ν) (fun _ => hν.isLaw)
      (fun r => tendsto_const_nhds), H.move_power hR hcard hK hpos hs (η := ε / 6) (by positivity),
      signal_small hh hK] with i i1 i2 i3 i4 i5 u hu
    obtain ⟨a1, a2⟩ := i2 u hu
    obtain ⟨b1, b2⟩ := i3 u hu
    have c1 := i1 u (hKη hu)
    simp only [← LR_x, ← power_eq] at c1
    change optPower (randPayoffs R (m i) (n i) α) (signal (m i) (n i) u) ν - η ≤
      power (signal (m i) (n i) u) ν (tradePayoff α (Y (m i) (n i))) at c1
    have c2 := (opt_unit hα0 hν.isLaw (i5 u hu) (subset_rfl (a := randPayoffs R (m i) (n i) α))
      (hrand _ _)).1 _ (trade_sub_rand R _ _ α ⟨y i, (hy i).adm, rfl⟩)
    have c3 := (abs_le.1 (i4 ν hν.isLaw u hu _ (trade_unit α (Y (m i) (n i))))).1
    change _ ≤ power (signal (m i) (n i) u) ν (tradePayoff α (y i)) at b1
    change -(ε / 6) ≤ power (signal (m i) (n i) (s i u)) ν (tradePayoff α (Y (m i) (n i))) -
      power (signal (m i) (n i) u) ν (tradePayoff α (Y (m i) (n i))) at c3
    have c4 := a2 _ (trade_sub_rand R _ _ α ⟨Y (m i) (n i), hY _ _, rfl⟩)
    have hε6 : ε / 6 ≤ ε := by linarith
    refine ⟨?_, sSup_close (fun f hf => (a2 f (trade_sub_rand R _ _ α hf)).trans (by linarith))
      ⟨_, ⟨y i, (hy i).adm, rfl⟩, by linarith⟩, sSup_close (fun f hf => (a2 f hf).trans (by linarith))
      ⟨_, trade_sub_rand R _ _ α ⟨y i, (hy i).adm, rfl⟩, by linarith⟩⟩
    rw [abs_le]
    constructor
    · linarith
    · linarith
  constructor
  · intro K hK hpos
    have k := key K hK hpos _ (unif_id K)
    simp only [Metric.tendstoUniformlyOn_iff, Real.dist_eq]
    refine ⟨fun ε hε => ?_, fun ε hε => ?_, fun ε hε => ?_⟩
    · filter_upwards [k (ε / 2) (half_pos hε)] with i hi u hu
      rw [abs_sub_comm]; exact (hi u hu).1.trans_lt (half_lt_self hε)
    · filter_upwards [k (ε / 2) (half_pos hε)] with i hi u hu
      rw [abs_sub_comm]; exact (hi u hu).2.1.trans_lt (half_lt_self hε)
    · filter_upwards [k (ε / 2) (half_pos hε)] with i hi u hu
      rw [abs_sub_comm]; exact (hi u hu).2.2.trans_lt (half_lt_self hε)
  · intro θ τ hθ hτ hlim
    have hs : TendstoUniformlyOn (fun i (_ : ℝ) => θ i ^ 2 * √(pairs (m i) (n i))) id atTop {τ} := by
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      filter_upwards [Metric.tendsto_nhds.1 hlim ε hε] with i hi u hu
      rw [Set.mem_singleton_iff.1 hu, dist_comm]; exact hi
    have k := key {τ} isCompact_singleton (fun u hu => by rw [Set.mem_singleton_iff.1 hu]; exact hτ)
      _ hs
    have hsig : ∀ᶠ i in atTop, signal (m i) (n i) (θ i ^ 2 * √(pairs (m i) (n i))) = θ i := by
      filter_upwards [hh.eventually_gt_atTop 0] with i hi
      rw [signal, mul_div_cancel_right₀ _ (Real.sqrt_pos.2 hi).ne', Real.sqrt_sq (hθ i).1.le]
    simp only [Metric.tendsto_nhds, Real.dist_eq]
    refine ⟨fun ε hε => ?_, fun ε hε => ?_, fun ε hε => ?_⟩
    · filter_upwards [k (ε / 2) (half_pos hε), hsig] with i hi h1
      have := (hi τ rfl).1; rw [h1] at this
      exact this.trans_lt (half_lt_self hε)
    · filter_upwards [k (ε / 2) (half_pos hε), hsig] with i hi h1
      have := (hi τ rfl).2.1; rw [h1] at this
      exact this.trans_lt (half_lt_self hε)
    · filter_upwards [k (ε / 2) (half_pos hε), hsig] with i hi h1
      have := (hi τ rfl).2.2; rw [h1] at this
      exact this.trans_lt (half_lt_self hε)

end MartingalePowerUnknownTickSizesSynthesis
