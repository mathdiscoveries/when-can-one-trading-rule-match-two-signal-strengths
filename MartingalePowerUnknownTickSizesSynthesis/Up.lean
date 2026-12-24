/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module


public import MartingalePowerUnknownTickSizesSynthesis.Down
public import MartingalePowerUnknownTickSizesSynthesis.Nulls
public import MartingalePowerUnknownTickSizesSynthesis.Duality

/-!
# From a Brownian dual pair to an upper bound for all decisions
-/

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace MartingalePowerUnknownTickSizesSynthesis

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators Classical NNReal ENNReal

variable {D : ℕ} {R : Finset ℝ} {G : Grid D} {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  {B A : Fin D → ℝ≥0 → Ω → ℝ}

/-- The upper bound when all laws have full support. -/
theorem transfer_up_full (hG : G.OK R) (hR : ∀ r ∈ R, 0 < r) (hcard : 2 ≤ R.card) {α : ℝ}
    (hα : 0 ≤ α ∧ α ≤ 1) {ν : {r // r ∈ R} → ℝ} (hν : FullLaw ν)
    (h : IsBrownianFamily (Sum.elim B A) P)
    {ℓ : ℝ → (Fin D → ℝ) → ℝ} {u : ℝ} (hℓ : Wgt {u} ℓ) {V : ℝ}
    (hV : IsGLB (dualSet P B A α fun ω => ℓ u (evid B A (ratio ν) 1 ω)) V)
    {νs : ℕ → {r // r ∈ R} → ℝ} (hlaw : ∀ i, FullLaw (νs i))
    (hlim : ∀ r, Tendsto (fun i => νs i r) atTop (𝓝 (ν r))) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in atTop, ∀ f ∈ randPayoffs R (G.m i) (G.n i) α,
      E0 (νs i) (fun ω => ℓ u (Zd G i ω) * f ω) ≤ V + ε := by
  have hP : IsProbabilityMeasure P := h.independent.isProbabilityMeasure
  have hu : u ∈ ({u} : Set ℝ) := Set.mem_singleton u
  set ρ := ratio ν with hρ
  have hρ0 : 0 < ρ := (ratio_mem_Ioo R hR hcard ν hν).1
  have hσ0 := sig_pos hR hcard hν
  have tℓ := hℓ.test ρ
  -- a nearly optimal dual pair
  obtain ⟨_, ⟨q, H, hH, rfl⟩, hq2⟩ := hV.exists_between (show V < V + ε / 4 by linarith)
  have hqV := hq2.2
  set Z := fun ω => ℓ u (evid B A ρ 1 ω) with hZ
  have hZ2 : MemLp Z 2 P := tℓ.memLp h hu ENNReal.ofNat_ne_top
  have hH2 : MemLp H 2 P := hH.1
  -- scores adapted to the laws
  set as : ℕ → Tk R → ℝ := fun i => aS (νs i) with has
  set bs : ℕ → Tk R → ℝ := fun i e => (sgn e.2 - √(1 - ρ ^ 2) * aS (νs i) e) / ρ with hbs
  have hsplit : ∀ i e, ρ * bs i e + √(1 - ρ ^ 2) * as i e = sgn e.2 := fun i e => by
    simp only [hbs, has]; field_simp; ring
  obtain ⟨hsec, hrat⟩ := tendsto_ratio (sec_pos hR hcard hν) hlim
  have hbSlim : ∀ e, Tendsto (fun i => bS (νs i) e) atTop (𝓝 (bS ν e)) := fun e =>
    tendsto_const_nhds.div hsec.sqrt (Real.sqrt_pos.2 (sec_pos hR hcard hν)).ne'
  have haSlim : ∀ e, Tendsto (fun i => as i e) atTop (𝓝 (aS ν e)) := fun e =>
    (tendsto_const_nhds.sub (hrat.mul (hbSlim e))).div
      ((tendsto_const_nhds.sub (hrat.pow 2)).sqrt) hσ0.ne'
  have hbslim : ∀ e, Tendsto (fun i => bs i e) atTop (𝓝 (bS ν e)) := fun e => by
    have h1 : bS ν e = (sgn e.2 - √(1 - ρ ^ 2) * aS ν e) / ρ := by
      rw [← sgn_split hR hcard hν e]; field_simp; ring
    rw [h1]
    exact (tendsto_const_nhds.sub ((haSlim e).const_mul _)).div_const _
  obtain ⟨κ, hκ, hs⟩ := exists_scores (bs := bs) (as := as) (fun i => (hlaw i).isLaw) hlim hbslim
    haSlim (fun i r => by
      simp only [hbs, aS_odd]
      simp only [sgn, ite_true, Bool.false_eq_true, ite_false]; ring)
    (fun i r => aS_odd _ r) (E1_bb hR hcard hν) (E1_aa hR hcard hν) (E1_ba hR hcard hν)
  have hZd : ∀ i (ω : Rec R (G.m i) (G.n i)), evP ρ (dpath G bs as i ω) = Zd G i ω := fun i ω =>
    Zd_eq hG (hsplit i) ω
  have hK : IsCompact ({u} : Set ℝ) := isCompact_singleton
  have hint0 : Integrable (fun ω => Z ω - q - H ω) P :=
    ((hZ2.sub (memLp_const q)).sub hH2).integrable (by norm_num)
  rcases le_or_gt q 0 with hq0 | hq0
  · -- a nonpositive constant gives the trivial bound
    have L1 := limit_unif hG hκ hs h hK tℓ (ε / 4) (by positivity)
    filter_upwards [L1] with i h1 f hf
    have h1' := (abs_lt.1 (h1 u hu)).2
    change E0 (νs i) (fun ω => ℓ u (evP ρ (dpath G bs as i ω))) - ∫ ω, Z ω ∂P < ε / 4 at h1'
    simp only [hZd] at h1'
    have h2 : E0 (νs i) (fun ω => ℓ u (Zd G i ω) * f ω) ≤ E0 (νs i) fun ω => ℓ u (Zd G i ω) :=
      E0_mono (hlaw i).isLaw fun ω => mul_le_of_le_one_right (hℓ.nonneg _ _) (hf.1 ω).2
    have h3 : ∫ ω, (Z ω - q - H ω) ∂P = ∫ ω, Z ω ∂P - q := by
      have a1 : Integrable (fun ω => Z ω - q) P :=
        (hZ2.sub (memLp_const q)).integrable (by norm_num)
      rw [integral_sub a1 (hH2.integrable (by norm_num)),
        integral_sub (hZ2.integrable (by norm_num)) (integrable_const _), hH.integral_eq_zero h]
      simp
    have h4 : ∫ ω, (Z ω - q - H ω) ∂P ≤ ∫ ω, max (Z ω - q - H ω) 0 ∂P := integral_le_pp hint0
    nlinarith
  · -- a positive constant gives a null density
    obtain ⟨I, hI, hIε⟩ := h.approx_of_orth (Set.range Sum.inr) hH2
      (hH.aestronglyMeasurable h) (hH.integral_eq_zero h) (fun x hx => hH.trigOrth h hx)
      (ε / 4) (by positivity)
    obtain ⟨L, hL, hIL⟩ := exists_terms hI
    set yy : (i : ℕ) → ℕ → Rec R (G.m i) (G.n i) → ℝ := fun i k ω => lstk G bs as i L k ω with hyy
    set thr : ℕ → ℝ := fun i => wt L * |G.δ i| * κ with hthr
    have hthr0 : ∀ i, 0 ≤ thr i := fun i =>
      mul_nonneg (mul_nonneg (wt_nonneg L) (abs_nonneg _)) hκ
    have hytk : ∀ i k ω, |atk (aX (as i) (yy i)) k ω| ≤ thr i := fun i k ω => by
      have h1 := lstk_abs_le (b := bs) (a := as) hG i L k ω
      unfold atk
      split_ifs with hk
      · simp only [aX, hyy]
        rw [abs_mul]
        exact mul_le_mul h1 (hs.bdda i _) (abs_nonneg _) ((abs_nonneg _).trans h1)
      · rw [abs_zero]; exact hthr0 i
    have hgain : ∀ i ω, gains (aX (as i) (yy i)) (G.n i) ω = tval L (dpath G bs as i ω) :=
      fun i ω => by
        rw [tval_dpath hG i (S := Set.range Sum.inr) (s := as i) (by rintro _ ⟨x, rfl⟩; rfl) hL, gains]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hk' := Finset.mem_range.1 hk
        simp only [atk, hk', dite_true, aX, hyy]
    have tI := test_tval (K := {u}) L hL
    have tm : Test {u} fun v p => max (ℓ v (evP ρ p) - (q + tval L p)) 0 :=
      (tℓ.sub ((Test.const q).add tI)).map (g := fun x => max x 0) (by fun_prop) zero_le_one
        fun x => by
          rw [abs_of_nonneg (le_max_right _ _)]
          exact max_le (by linarith [le_abs_self x]) (by positivity)
    have L1 := limit_unif hG hκ hs h hK tm (ε / 4) (by positivity)
    have hthrlim : Tendsto thr atTop (𝓝 0) := by
      simpa [hthr] using (hG.δ0.abs.const_mul (wt L)).mul_const κ
    have L2 := hthrlim.eventually_lt_const (show (0 : ℝ) < ε / 4 by positivity)
    filter_upwards [L1, L2] with i h1 h2 f hf
    have h1' := (abs_lt.1 (h1 u hu)).2
    have hfin := rand_upper (hlaw i).isLaw (E1_odd (aS_odd (νs i)))
      (E1_ax hR hcard (hlaw i)) (fun k => lstk_pastDep hG i hL k) hq0 (hthr0 i) (hytk i) hf
      (ℓ := fun ω => ℓ u (Zd G i ω)) fun ω => hℓ.nonneg _ _
    have hgE : (fun ω => max (ℓ u (Zd G i ω) - (q + gains (aX (as i) (yy i)) (G.n i) ω)) 0) =
        fun ω => max (ℓ u (Zd G i ω) - (q + tval L (dpath G bs as i ω))) 0 := by
      funext ω; rw [hgain]
    change _ ≤ _ + _ + E0 (νs i) (fun ω => max (ℓ u (Zd G i ω) -
      (q + gains (aX (as i) (yy i)) (G.n i) ω)) 0) at hfin
    rw [hgE] at hfin
    set J := fun ω => tval L fun x r => Sum.elim B A x r ω with hJ
    change E0 (νs i) (fun ω => max (ℓ u (evP ρ (dpath G bs as i ω)) -
      (q + tval L (dpath G bs as i ω))) 0) - ∫ ω, max (Z ω - (q + J ω)) 0 ∂P < ε / 4 at h1'
    simp only [hZd] at h1'
    have hJ2 : MemLp J 2 P := tI.memLp h hu ENNReal.ofNat_ne_top
    have hHJ : MemLp (fun ω => H ω - J ω) 2 P := hH2.sub hJ2
    have h3 : ∫ ω, |H ω - J ω| ∂P ≤ ε / 4 := by
      refine (integral_abs_le_nrm hHJ).trans (le_trans (le_of_eq ?_) hIε.le)
      congr 1
      funext ω
      simp only [hJ, hIL]
    have h4 : ∫ ω, max (Z ω - (q + J ω)) 0 ∂P ≤ ∫ ω, max (Z ω - q - H ω) 0 ∂P + ε / 4 := by
      have i1 : Integrable (fun ω => max (Z ω - q - H ω) 0) P := hint0.pos_part
      have i2 : Integrable (fun ω => |H ω - J ω|) P := (hHJ.integrable (by norm_num)).abs
      have i3 : Integrable (fun ω => max (Z ω - (q + J ω)) 0) P :=
        ((hZ2.sub ((memLp_const q).add hJ2)).integrable (by norm_num)).pos_part
      have h5 := integral_mono i3 (i1.add i2) fun ω => (show max (Z ω - (q + J ω)) 0 ≤
          max (Z ω - q - H ω) 0 + |H ω - J ω| from max_le
        (by linarith [le_max_left (Z ω - q - H ω) 0, le_abs_self (H ω - J ω)])
        (add_nonneg (le_max_right _ _) (abs_nonneg _)))
      have h6 := integral_add i1 i2
      exact h5.trans ((le_of_eq h6).trans (add_le_add_right h3 _))
    linarith

/-- **No randomized decision exceeds the Brownian value in the limit.** -/
theorem transfer_up (hG : G.OK R) (hR : ∀ r ∈ R, 0 < r) (hcard : 2 ≤ R.card) {α : ℝ}
    (hα : 0 ≤ α ∧ α ≤ 1) {ν : {r // r ∈ R} → ℝ} (hν : FullLaw ν)
    (h : IsBrownianFamily (Sum.elim B A) P)
    {ℓ : ℝ → (Fin D → ℝ) → ℝ} {u : ℝ} (hℓ : Wgt {u} ℓ) {V : ℝ}
    (hV : IsGLB (dualSet P B A α fun ω => ℓ u (evid B A (ratio ν) 1 ω)) V)
    {νs : ℕ → {r // r ∈ R} → ℝ} (hlaw : ∀ i, IsLaw (νs i))
    (hlim : ∀ r, Tendsto (fun i => νs i r) atTop (𝓝 (ν r))) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in atTop, ∀ f ∈ randPayoffs R (G.m i) (G.n i) α,
      E0 (νs i) (fun ω => ℓ u (Zd G i ω) * f ω) ≤ V + ε := by
  have h1 : ∀ᶠ i in atTop, FullLaw (νs i) := by
    have h2 := eventually_all.2 fun r => (hlim r).eventually_const_lt (hν.1 r)
    exact h2.mono fun i hi => ⟨hi, (hlaw i).2⟩
  set νs' : ℕ → {r // r ∈ R} → ℝ := fun i => if FullLaw (νs i) then νs i else ν with hνs'
  have h3 : ∀ i, FullLaw (νs' i) := fun i => by
    by_cases hi : FullLaw (νs i)
    · simp only [hνs', hi, ite_true]
    · simp only [hνs', hi, ite_false]; exact hν
  have h4 : ∀ᶠ i in atTop, νs' i = νs i := h1.mono fun i hi => by simp only [hνs', hi, ite_true]
  have h5 : ∀ r, Tendsto (fun i => νs' i r) atTop (𝓝 (ν r)) := fun r =>
    (hlim r).congr' (h4.mono fun i hi => (congrFun hi r).symm)
  filter_upwards [transfer_up_full hG hR hcard hα hν h hℓ hV h3 h5 hε, h4] with i h6 h7
  rwa [h7] at h6

/-- Nearby parameters give nearby weights, along the grid. -/
theorem weight_equi (hG : G.OK R) (hR : ∀ r ∈ R, 0 < r) (hcard : 2 ≤ R.card)
    {ν : {r // r ∈ R} → ℝ} (hν : FullLaw ν) (h : IsBrownianFamily (Sum.elim B A) P) {K : Set ℝ}
    (hK : IsCompact K) {ℓ : ℝ → (Fin D → ℝ) → ℝ} (hℓ : Wgt K ℓ)
    {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ νs : ℕ → {r // r ∈ R} → ℝ, (∀ i, IsLaw (νs i)) →
      (∀ r, Tendsto (fun i => νs i r) atTop (𝓝 (ν r))) →
      ∀ᶠ i in atTop, ∀ u ∈ K, ∀ v ∈ K, |u - v| ≤ δ →
      E0 (νs i) (fun ω => |ℓ u (Zd G i ω) - ℓ v (Zd G i ω)|) ≤ ε := by
  have hP : IsProbabilityMeasure P := h.independent.isProbabilityMeasure
  set ρ := ratio ν with hρ
  have tℓ := hℓ.test ρ
  set g : ℝ × ℝ → ℝ := fun p => ∫ ω, |ℓ p.1 (evid B A ρ 1 ω) - ℓ p.2 (evid B A ρ 1 ω)| ∂P with hg
  have hgc : ContinuousOn g (K ×ˢ K) := by
    obtain ⟨C, M, hC, hM, hb⟩ := hℓ.growth
    have hd : Integrable (fun ω => 2 * (C * Real.exp (M * ∑ j, |evid B A ρ 1 ω j|))) P := by
      have h1 : Test K fun _ (p : Path D) => C * Real.exp (M * ∑ j, |evP ρ p j|) :=
        Test.weight (ℓ := fun _ z => C * Real.exp (M * ∑ j, |z j|)) ρ (by fun_prop) hC hM
          fun u _ z => by rw [abs_of_nonneg (by positivity)]
      by_cases hne : K.Nonempty
      · obtain ⟨u, hu⟩ := hne
        exact ((h1.memLp h hu (p := 1) ENNReal.one_ne_top).integrable le_rfl).const_mul 2
      · obtain ⟨s, Ψ, a1, a2, a3, C', M', a4, a5, -⟩ := h1
        have h2 : Test (Set.univ : Set ℝ) fun _ (p : Path D) => C * Real.exp (M * ∑ j, |evP ρ p j|) :=
          Test.weight (ℓ := fun _ z => C * Real.exp (M * ∑ j, |z j|)) ρ (by fun_prop) hC hM
            fun u _ z => by rw [abs_of_nonneg (by positivity)]
        exact ((h2.memLp h (Set.mem_univ 0) (p := 1) ENNReal.one_ne_top).integrable le_rfl).const_mul 2
    refine continuousOn_of_dominated (fun p hp => ?_) (fun p hp => ?_) hd ?_
    · exact ((tℓ.memLp h hp.1 (p := 1) ENNReal.one_ne_top).sub
        (tℓ.memLp h hp.2 (p := 1) ENNReal.one_ne_top)).aestronglyMeasurable.norm
    · refine Eventually.of_forall fun ω => ?_
      rw [Real.norm_eq_abs, abs_abs]
      have := hb p.1 hp.1 (evid B A ρ 1 ω)
      have := hb p.2 hp.2 (evid B A ρ 1 ω)
      exact (abs_sub _ _).trans (by linarith)
    · refine Eventually.of_forall fun ω => Continuous.continuousOn ?_
      exact ((hℓ.cont.comp (continuous_fst.prodMk continuous_const)).sub
        (hℓ.cont.comp (continuous_snd.prodMk continuous_const))).abs
  obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuousOn_iff.1
    ((hK.prod hK).uniformContinuousOn_of_continuous hgc) (ε / 4) (by positivity)
  have hdiag : ∀ u ∈ K, ∀ v ∈ K, dist u v < δ → g (u, v) < ε / 4 := fun u hu v hv huv => by
    have h1 := huc (u, v) ⟨hu, hv⟩ (v, v) ⟨hv, hv⟩ (by
      rw [Prod.dist_eq, dist_self]; exact max_lt huv hδ)
    have h2 : g (v, v) = 0 := by simp [hg]
    rw [h2, Real.dist_eq, sub_zero] at h1
    exact (le_abs_self _).trans_lt h1
  obtain ⟨t, htK, htf, hcov⟩ := finite_cover_balls_of_compact hK (show 0 < δ / 2 by positivity)
  refine ⟨δ / 4, by positivity, fun νs hlaw hlim => ?_⟩
  obtain ⟨κ, hκ, hs⟩ := exists_scores (bs := fun _ => bS ν) (as := fun _ => aS ν) hlaw hlim
    (fun e => tendsto_const_nhds) (fun e => tendsto_const_nhds) (fun _ r => bS_odd ν r)
    (fun _ r => aS_odd ν r) (E1_bb hR hcard hν) (E1_aa hR hcard hν) (E1_ba hR hcard hν)
  have hZd : ∀ i (ω : Rec R (G.m i) (G.n i)),
      evP ρ (dpath G (fun _ => bS ν) (fun _ => aS ν) i ω) = Zd G i ω := fun i ω =>
    Zd_eq hG (sgn_split hR hcard hν) ω
  have hconv : ∀ v ∈ t, ∀ᶠ i in atTop, ∀ u ∈ K, |E0 (νs i) (fun ω =>
      |ℓ u (Zd G i ω) - ℓ v (Zd G i ω)|) - g (u, v)| < ε / 4 := fun v hv => by
    have tv : Test K fun u p => |ℓ u (evP ρ p) - ℓ v (evP ρ p)| := by
      have h1 : Test K fun _ p => ℓ v (evP ρ p) := by
        obtain ⟨C, M, hC, hM, hb⟩ := hℓ.growth
        exact Test.weight (ℓ := fun _ z => ℓ v z) ρ
          (hℓ.cont.comp (continuous_const.prodMk continuous_snd)) hC hM fun _ _ z => hb v (htK hv) z
      exact (tℓ.sub h1).map continuous_abs zero_le_one fun x => by rw [abs_abs]; linarith
    have := limit_unif hG hκ hs h hK tv (ε / 4) (by positivity)
    refine this.mono fun i hi u hu => ?_
    have h2 := hi u hu
    change |E0 (νs i) (fun ω => |ℓ u (evP ρ (dpath G (fun _ => bS ν) (fun _ => aS ν) i ω)) -
      ℓ v (evP ρ (dpath G (fun _ => bS ν) (fun _ => aS ν) i ω))|) - g (u, v)| < ε / 4 at h2
    simpa only [hZd] using h2
  have hconv' := (htf.eventually_all (l := atTop) (p := fun v i => ∀ u ∈ K, |E0 (νs i) (fun ω =>
      |ℓ u (Zd G i ω) - ℓ v (Zd G i ω)|) - g (u, v)| < ε / 4)).2 hconv
  filter_upwards [hconv'] with i hi u hu v hv huv
  obtain ⟨w, hw, huw⟩ := Set.mem_iUnion₂.1 (hcov hu)
  have huw' : dist u w < δ / 2 := huw
  have hvw : dist v w < δ := by
    have h1 : dist v u ≤ δ / 4 := by rw [dist_comm, Real.dist_eq]; exact huv
    linarith [dist_triangle v u w]
  have h1 := (abs_lt.1 (hi w hw u hu)).2
  have h2 := (abs_lt.1 (hi w hw v hv)).2
  have h3 := hdiag u hu w (htK hw) (by linarith)
  have h4 := hdiag v hv w (htK hw) hvw
  have h5 : E0 (νs i) (fun ω => |ℓ u (Zd G i ω) - ℓ v (Zd G i ω)|) ≤
      E0 (νs i) (fun ω => |ℓ u (Zd G i ω) - ℓ w (Zd G i ω)|) +
        E0 (νs i) fun ω => |ℓ v (Zd G i ω) - ℓ w (Zd G i ω)| := by
    rw [← E0_add]
    exact E0_mono (hlaw i) fun ω => by
      have := abs_sub_le (ℓ u (Zd G i ω)) (ℓ w (Zd G i ω)) (ℓ v (Zd G i ω))
      rwa [abs_sub_comm (ℓ w (Zd G i ω)) (ℓ v (Zd G i ω))] at this
  linarith

end MartingalePowerUnknownTickSizesSynthesis
