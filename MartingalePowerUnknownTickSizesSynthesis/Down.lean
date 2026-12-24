/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module


public import MartingalePowerUnknownTickSizesSynthesis.Trades
public import MartingalePowerUnknownTickSizesSynthesis.TrigList
public import MartingalePowerUnknownTickSizesSynthesis.ScorePair
public import MartingalePowerUnknownTickSizesSynthesis.Payoff

/-!
# From a Brownian payoff to trading rules

Let `R` have at least two magnitudes, all positive, let `0 ≤ α ≤ 1`, and let the grid satisfy
`Grid.OK`. Take a compact set of parameters, weights on it that satisfy `Wgt`, a Brownian payoff of
level `α` and an error `ε > 0`. There are trading rules along the grid whose weighted means are
eventually at least those of the payoff minus `ε`, uniformly over the parameters. The rules depend
on the grid, on the weights, on the payoff, on the error and on the limiting full-support magnitude
law. They work for every sequence of magnitude laws that converges to that limit.
-/

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace MartingalePowerUnknownTickSizesSynthesis

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators Classical NNReal ENNReal

variable {D : ℕ} {R : Finset ℝ}

/-- Continuous nonnegative weights with exponential growth, uniformly over parameters in `K`. -/
structure Wgt (K : Set ℝ) (ℓ : ℝ → (Fin D → ℝ) → ℝ) : Prop where
  cont : Continuous fun p : ℝ × (Fin D → ℝ) => ℓ p.1 p.2
  nonneg : ∀ u z, 0 ≤ ℓ u z
  growth : ∃ C M : ℝ, 0 ≤ C ∧ 0 ≤ M ∧ ∀ u ∈ K, ∀ z, |ℓ u z| ≤ C * Real.exp (M * ∑ j, |z j|)

theorem Wgt.test {K : Set ℝ} {ℓ : ℝ → (Fin D → ℝ) → ℝ} (h : Wgt K ℓ) (ρ : ℝ) :
    Test K fun u p => ℓ u (evP ρ p) := by
  obtain ⟨C, M, hC, hM, hb⟩ := h.growth
  exact Test.weight ρ h.cont hC hM hb

/-- The evidence of a grid: weighted sums of the tick signs. -/
def Zd (G : Grid D) (i : ℕ) (ω : Rec R (G.m i) (G.n i)) : Fin D → ℝ := fun j =>
  ∑ t ∈ Finset.range (G.n i), G.c i j t (sig ω) * atk (fun _ _ e => sgn e.2) t ω

variable {G : Grid D}

theorem Zd_eq (hG : G.OK R) {b a : ℕ → Tk R → ℝ} {ρ : ℝ} {i : ℕ}
    (hb : ∀ e, ρ * b i e + √(1 - ρ ^ 2) * a i e = sgn e.2) (ω : Rec R (G.m i) (G.n i)) :
    evP ρ (dpath G b a i ω) = Zd G i ω := by
  funext j
  simp only [evP, dpath, pth, gains, hG.one i, Zd, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t ht => ?_
  have ht' := Finset.mem_range.1 ht
  simp only [atk, ht', dite_true, sc, crd, Sum.elim_inl, Sum.elim_inr, id, ← hb]
  ring

theorem Zd_pastDep (hG : G.OK R) (i : ℕ) (g : (Fin D → ℝ) → ℝ) :
    PastDep (G.n i - G.k₁ i) fun ω : Rec R (G.m i) (G.n i) => g (Zd G i ω) := fun ω ω' h => by
  refine congrArg g (funext fun j => ?_)
  refine Finset.sum_congr rfl fun t ht => ?_
  by_cases h1 : G.n i - G.k₁ i ≤ t
  · rw [hG.late i j t _ h1, hG.late i j t _ h1, zero_mul, zero_mul]
  · have h1' := not_le.1 h1
    have h2 := (hG.dep i j t).pastDep (R := R) (n := G.n i) (t := t) le_rfl ω ω' (h.mono h1'.le)
    simp only at h2
    have h3 : atk (fun _ (_ : Rec R (G.m i) (G.n i)) e => sgn e.2) t ω =
        atk (fun _ (_ : Rec R (G.m i) (G.n i)) e => sgn e.2) t ω' := by
      unfold atk
      split_ifs with h4
      · rw [h.2 ⟨t, h4⟩ h1']
      · rfl
    rw [h2, h3]

/-- A function of the record that ignores the magnitudes of the ticks before `k₀`. -/
def LateDep {m n : ℕ} (k₀ : ℕ) (f : Rec R m n → ℝ) : Prop := ∀ ω ω' : Rec R m n, ω.1 = ω'.1 →
  (∀ t, (ω.2 t).2 = (ω'.2 t).2) → (∀ t : Fin n, k₀ ≤ t.val → ω.2 t = ω'.2 t) → f ω = f ω'

theorem sig_congr {m n : ℕ} {ω ω' : Rec R m n} (h1 : ω.1 = ω'.1)
    (h2 : ∀ t, (ω.2 t).2 = (ω'.2 t).2) : sig ω = sig ω' := by
  funext k
  unfold sig
  split_ifs
  · rw [h1]
  · rw [h2]
  · rfl

theorem dpath_late (hG : G.OK R) (b a : ℕ → Tk R → ℝ) (i : ℕ) {ω ω' : Rec R (G.m i) (G.n i)}
    (h1 : ω.1 = ω'.1) (h2 : ∀ t, (ω.2 t).2 = (ω'.2 t).2)
    (h3 : ∀ t : Fin (G.n i), G.k₀ i ≤ t.val → ω.2 t = ω'.2 t) :
    dpath G b a i ω = dpath G b a i ω' := by
  funext x r
  simp only [dpath, pth, gains]
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold atk
  split_ifs with hk
  · simp only [sig_congr h1 h2]
    by_cases hk0 : k < G.k₀ i
    · rw [hG.early i _ k _ hk0, zero_mul, zero_mul]
    · rw [h3 ⟨k, hk⟩ (not_lt.1 hk0)]
  · rfl

theorem lstk_late (hG : G.OK R) (b a : ℕ → Tk R → ℝ) (i : ℕ) (L : List (Trm D)) (k : ℕ)
    {ω ω' : Rec R (G.m i) (G.n i)}
    (h1 : ω.1 = ω'.1) (h2 : ∀ t, (ω.2 t).2 = (ω'.2 t).2)
    (h3 : ∀ t : Fin (G.n i), G.k₀ i ≤ t.val → ω.2 t = ω'.2 t) :
    lstk G b a i L k ω = lstk G b a i L k ω' := by
  unfold lstk
  rw [dpath_late hG b a i h1 h2 h3, sig_congr h1 h2]

/-- The payoff of the trading rule ignores early magnitudes when its stakes start late. -/
theorem rule_late {m n : ℕ} {α thr bst : ℝ} {N k₀ : ℕ} {y : ℕ → Rec R m n → ℝ} (hk : k₀ ≤ N)
    (hy : ∀ k ω, k < k₀ → y k ω = 0)
    (hyl : ∀ k, LateDep k₀ (y k)) : LateDep k₀ (tradePayoff α (rule α thr bst N y)) := by
  intro ω ω' h1 h2 h3
  have key : ∀ k, capr α thr bst N y k ω = capr α thr bst N y k ω' := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [capr, capr, ih]
      congr 1
      by_cases hk0 : k < k₀
      · have : ∀ ω'' c, stk thr bst N y k c ω'' = 0 := fun ω'' c => by
          rw [stk, ite_eq_left (hk0.trans_le hk), hy k ω'' hk0, ite_self]
        rw [this, this, zero_mul, zero_mul]
      · have e1 : tk k ω = tk k ω' := by
          unfold tk
          split_ifs with hkn
          · rw [tick, tick, h3 ⟨k, hkn⟩ (not_lt.1 hk0)]
          · rfl
        rw [e1, stk, stk, hyl k ω ω' h1 h2 h3]
  rw [payoff_rule, payoff_rule, key]

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {B A : Fin D → ℝ≥0 → Ω → ℝ}

theorem Test.bdd {W : Fin D ⊕ Fin D → ℝ≥0 → Ω → ℝ} (h : IsBrownianFamily W P) {K : Set ℝ}
    {Φ : ℝ → Path D → ℝ} (hΦ : Test K Φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ K, ∫ ω, |Φ u fun x r => W x r ω| ∂P ≤ C := by
  have hP : IsProbabilityMeasure P := h.independent.isProbabilityMeasure
  have hi := fun u (hu : u ∈ K) => (hΦ.memLp h hu (p := 1) ENNReal.one_ne_top).integrable le_rfl
  obtain ⟨s, Ψ, c1, t1, e1, C, M, hC, hM, b1⟩ := hΦ
  have h1 := (memLp_exp_vals h s hM (p := 1) ENNReal.one_ne_top).integrable le_rfl
  refine ⟨∫ ω, C * Real.exp (M * ∑ q, |vals s (fun x r => W x r ω) q|) ∂P,
    integral_nonneg fun _ => by positivity, fun u hu => ?_⟩
  refine integral_mono (hi u hu).abs (h1.const_mul C) fun ω => ?_
  simp only [e1]
  exact b1 u hu _

theorem exists_max_mag (hR : ∀ r ∈ R, 0 < r) (hcard : 2 ≤ R.card) :
    ∃ bst ∈ R, 0 < bst ∧ ∀ r ∈ R, r ≤ bst := by
  have hne : R.Nonempty := Finset.card_pos.1 (by omega)
  exact ⟨R.max' hne, R.max'_mem hne, hR _ (R.max'_mem hne), fun r hr => R.le_max' r hr⟩

/-- Admissible stakes that wait for `k₀` ticks and whose payoff ignores the magnitudes of these
ticks. -/
structure Good {m n : ℕ} (α : ℝ) (k₀ : ℕ) (y : Fin n → Rec R m n → ℝ) : Prop where
  adm : Adm α y
  late : LateDep k₀ (tradePayoff α y)
  zero : ∀ t ω, t.val < k₀ → y t ω = 0

/-- **Trading rules reach the weighted means of a Brownian payoff from below, up to a given
error.** -/
theorem transfer_down (hG : G.OK R) (hR : ∀ r ∈ R, 0 < r) (hcard : 2 ≤ R.card) {α : ℝ}
    (hα : 0 ≤ α ∧ α ≤ 1) {ν : {r // r ∈ R} → ℝ} (hν : FullLaw ν)
    (h : IsBrownianFamily (Sum.elim B A) P) {K : Set ℝ} (hK : IsCompact K)
    {ℓ : ℝ → (Fin D → ℝ) → ℝ} (hℓ : Wgt K ℓ) {F : Ω → ℝ} (hF : IsBrownianPayoff P B A α F)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ y : (i : ℕ) → Fin (G.n i) → Rec R (G.m i) (G.n i) → ℝ, (∀ i, Good α (G.k₀ i) (y i)) ∧
      ∀ νs : ℕ → {r // r ∈ R} → ℝ, (∀ i, IsLaw (νs i)) →
        (∀ r, Tendsto (fun i => νs i r) atTop (𝓝 (ν r))) → ∀ᶠ i in atTop, ∀ u ∈ K,
          ∫ ω, F ω * ℓ u (evid B A (ratio ν) 1 ω) ∂P - ε ≤
            E0 (νs i) fun ω => ℓ u (Zd G i ω) * tradePayoff α (y i) ω := by
  have hP : IsProbabilityMeasure P := h.independent.isProbabilityMeasure
  obtain ⟨bst, hbR, hb0, hb⟩ := exists_max_mag hR hcard
  have hsv := Real.sqrt_pos.2 (sec_pos hR hcard hν)
  set ρ := ratio ν with hρ
  -- moment bound for the weights
  have tℓ := hℓ.test ρ
  obtain ⟨Q, hQ0, hQ⟩ := (tℓ.mul tℓ).bdd h
  -- the size of the approximation
  obtain ⟨t, ht0, htε⟩ : ∃ t : ℝ, 0 < t ∧
      √Q * t + t + √(Q + 1) * √(6 * t) + t < ε := by
    have hc : Continuous fun t : ℝ => √Q * t + t + √(Q + 1) * √(6 * t) + t := by fun_prop
    have h0 : (fun t : ℝ => √Q * t + t + √(Q + 1) * √(6 * t) + t) 0 < ε := by simpa using hε
    have h1 := (hc.tendsto 0).eventually_lt_const h0
    obtain ⟨t, h2, h3⟩ := ((h1.filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)))).exists
    exact ⟨t, h3, h2⟩
  -- a trigonometric approximation
  have hF2 : MemLp F 2 P := hF.memLp h
  obtain ⟨-, hFm, hFα, hFo⟩ := (payoff_iff h).1 hF
  have hX2 : MemLp (fun ω => F ω - α) 2 P := hF2.sub (memLp_const α)
  obtain ⟨I, hI, hIε⟩ := h.approx_of_orth (Set.range Sum.inl) hX2
    (hFm.sub (aesm_past_const 1 α)) (by
      rw [integral_sub (hF2.integrable (by norm_num)) (integrable_const _), hFα]; simp)
    (fun x hx => by
      rcases x with x | x
      · exact absurd ⟨x, rfl⟩ hx
      · exact TrigOrth.sub h hF2 (memLp_const α) (hFo x) (trigOrth_const h α _)) t ht0
  obtain ⟨L, hL, hIL⟩ := exists_terms hI
  -- the stakes
  set bs : ℕ → Tk R → ℝ := fun _ => bS ν
  set as : ℕ → Tk R → ℝ := fun _ => aS ν
  set yy : (i : ℕ) → ℕ → Rec R (G.m i) (G.n i) → ℝ := fun i k ω =>
    lstk G bs as i L k ω / √(sec ν) with hyy
  set thr : ℕ → ℝ := fun i => wt L * |G.δ i| * (bst / √(sec ν)) with hthr
  have hthr0 : ∀ i, 0 ≤ thr i := fun i =>
    mul_nonneg (mul_nonneg (wt_nonneg L) (abs_nonneg _)) (by positivity)
  have hyp : ∀ i k, PastDep k (yy i k) := fun i k ω ω' hs => by
    simp only [hyy, lstk_pastDep hG i hL k ω ω' hs]
  have hytk : ∀ i k ω, |yy i k ω * tk k ω| ≤ thr i := fun i k ω => by
    have h1 := lstk_abs_le (b := bs) (a := as) hG i L k ω
    rcases tk_abs_le hR hb k ω with h2 | h2
    · simp only [hyy]
      rw [abs_mul, abs_div, abs_of_pos hsv, div_mul_eq_mul_div, hthr]
      simp only
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (mul_le_mul h1 h2 (abs_nonneg _) ((abs_nonneg _).trans h1))
        hsv.le
    · have : tk k ω = 0 := by simp [tk, not_lt.2 h2]
      rw [this, mul_zero, abs_zero]; exact hthr0 i
  have hylate : ∀ i k ω, G.n i - G.k₁ i ≤ k → yy i k ω = 0 := fun i k ω hk => by
    simp only [hyy]; rw [lstk_zero (fun j x => hG.late i j k x hk), zero_div]
  have hyearly : ∀ i k ω, k < G.k₀ i → yy i k ω = 0 := fun i k ω hk => by
    simp only [hyy]; rw [lstk_zero (fun j x => hG.early i j k x hk), zero_div]
  have hkle := hG.k_le
  refine ⟨fun i => rule α (thr i) bst (G.n i - G.k₁ i) (yy i),
    fun i => ⟨rule_adm hR hb hb0 hα (hyp i) (hytk i),
      rule_late (by have := hkle i; omega) (hyearly i) fun k ω ω' h1 h2 h3 => by
        simp only [hyy, lstk_late hG bs as i L k h1 h2 h3],
      fun t ω ht => by
        have h0 : t.val < G.n i - G.k₁ i := by have := hkle i; omega
        change stk (thr i) bst (G.n i - G.k₁ i) (yy i) t _ ω = 0
        rw [stk, ite_eq_left h0, hyearly i t ω ht, ite_self]⟩,
    fun νs hlaw hlim => ?_⟩
  -- the scores
  obtain ⟨κ, hκ, hs⟩ := exists_scores (bs := bs) (as := as) hlaw hlim
    (fun e => tendsto_const_nhds) (fun e => tendsto_const_nhds) (fun _ r => bS_odd ν r)
    (fun _ r => aS_odd ν r) (E1_bb hR hcard hν) (E1_aa hR hcard hν) (E1_ba hR hcard hν)
  have hZ : ∀ i (ω : Rec R (G.m i) (G.n i)), evP ρ (dpath G bs as i ω) = Zd G i ω := fun i ω =>
    Zd_eq hG (sgn_split hR hcard hν) ω
  have hgain : ∀ i ω, gains (yX (yy i)) (G.n i) ω = tval L (dpath G bs as i ω) := fun i ω => by
    rw [tval_dpath hG i (S := Set.range Sum.inl) (s := bS ν) (by rintro _ ⟨x, rfl⟩; rfl) hL, gains]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' := Finset.mem_range.1 hk
    simp only [atk, hk', dite_true, yX, hyy, px, bS]; ring
  -- limits
  have tI := test_tval (K := K) L hL
  have tC : Test K fun _ p => α + tval L p := (Test.const α).add tI
  have hclip : Continuous clip := by unfold clip; fun_prop
  have tcl : Test K fun _ p => clip (α + tval L p) := tC.map hclip zero_le_one fun x => by
    rw [abs_of_nonneg (clip_mem x).1]; linarith [(clip_mem x).2, abs_nonneg x]
  have tn : Test K fun _ p => max (-(α + tval L p)) 0 :=
    tC.map (g := fun x => max (-x) 0) (by fun_prop) zero_le_one fun x => by
      rw [abs_of_nonneg (le_max_right _ _)]
      exact max_le (by linarith [neg_abs_le x]) (by positivity)
  have tp : Test K fun _ p => max (α + tval L p - 1) 0 :=
    tC.map (g := fun x => max (x - 1) 0) (by fun_prop) zero_le_one fun x => by
      rw [abs_of_nonneg (le_max_right _ _)]
      exact max_le (by linarith [le_abs_self x]) (by positivity)
  have L1 := limit_unif hG hκ hs h hK (tℓ.mul tcl) t ht0
  have L2 := limit_unif hG hκ hs h hK (tℓ.mul tℓ) 1 one_pos
  have L3 := limit_unif hG hκ hs h hK tn t ht0
  have L4 := limit_unif hG hκ hs h hK tp t ht0
  have hthrlim : Tendsto thr atTop (𝓝 0) := by
    simpa [hthr] using (hG.δ0.abs.const_mul (wt L)).mul_const (bst / √(sec ν))
  have L5 := hthrlim.eventually_lt_const (show (0 : ℝ) < min (1 / 2) (t / 2) from
    lt_min (by norm_num) (by positivity))
  -- the final phase
  have hνb := hν.1 ⟨bst, hbR⟩
  have hνb1 : ν ⟨bst, hbR⟩ ≤ 1 := by
    rw [← hν.2]; exact Finset.single_le_sum (fun r _ => (hν.1 r).le) (Finset.mem_univ _)
  have L6 := (hlim ⟨bst, hbR⟩).eventually_const_lt (show ν ⟨bst, hbR⟩ / 2 < ν ⟨bst, hbR⟩ by linarith)
  have L7 : Tendsto (fun i => (1 - ν ⟨bst, hbR⟩ / 4) ^ G.k₁ i * √(Q + 1)) atTop (𝓝 0) := by
    have := ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := 1 - ν ⟨bst, hbR⟩ / 4) (by linarith)
      (by linarith)).comp hG.k₁_top).mul_const √(Q + 1)
    simpa using this
  have L8 := L7.eventually_lt_const ht0
  filter_upwards [L1, L2, L3, L4, L5, L6, L8] with i h1 h2 h3 h4 h5 h6 h8
  intro u hu
  -- Brownian side
  set Z := fun ω => ℓ u (evid B A ρ 1 ω) with hZdef
  have hZ2 : MemLp Z 2 P := tℓ.memLp h hu ENNReal.ofNat_ne_top
  have hZn : nrm P Z ≤ √Q := by
    refine Real.sqrt_le_sqrt ((integral_mono ?_ ?_ fun ω => ?_).trans (hQ u hu))
    · exact hZ2.integrable_sq
    · exact (((tℓ.mul tℓ).memLp h hu (p := 1) ENNReal.one_ne_top).integrable le_rfl).abs
    · change Z ω ^ 2 ≤ |Z ω * Z ω|
      rw [abs_mul_self, sq]
  set J := fun ω => α + tval L fun x r => Sum.elim B A x r ω with hJ
  have hJ2 : MemLp J 2 P := tC.memLp h hu ENNReal.ofNat_ne_top
  have hFJ2 : MemLp (fun ω => F ω - J ω) 2 P := hF2.sub hJ2
  have hFJ : nrm P (fun ω => F ω - J ω) ≤ t := by
    refine le_trans (le_of_eq ?_) hIε.le
    congr 1
    funext ω
    simp only [hJ, hIL]; ring
  have hFJ1 : ∫ ω, |F ω - J ω| ∂P ≤ t := (integral_abs_le_nrm hFJ2).trans hFJ
  have hcl2 : MemLp (fun ω => clip (J ω)) 2 P := tcl.memLp h hu ENNReal.ofNat_ne_top
  have b1 : ∫ ω, F ω * Z ω ∂P - √Q * t ≤ ∫ ω, Z ω * clip (J ω) ∂P := by
    have hd2 : MemLp (fun ω => F ω - clip (J ω)) 2 P := hF2.sub hcl2
    have a1 := abs_integral_mul_le hZ2 hd2
    have a2 : nrm P (fun ω => F ω - clip (J ω)) ≤ t := by
      refine (nrm_le_of_sq_le hFJ2.integrable_sq ?_).trans hFJ
      filter_upwards [hF.1] with ω hω
      have := abs_clip_sub (F ω) (J ω)
      rw [clip_of_mem hω.1 hω.2] at this
      exact sq_le_sq.2 this
    have a3 : ∫ ω, Z ω * (F ω - clip (J ω)) ∂P = ∫ ω, F ω * Z ω ∂P - ∫ ω, Z ω * clip (J ω) ∂P := by
      rw [← integral_sub (integrable_mul' hF2 hZ2) (integrable_mul' hZ2 hcl2)]
      exact integral_congr_ae (Eventually.of_forall fun ω => by ring)
    rw [a3] at a1
    have a4 := (le_abs_self _).trans (a1.trans (mul_le_mul hZn a2 (nrm_nonneg _) (Real.sqrt_nonneg _)))
    linarith
  have hin : ∀ {Φ : ℝ → Path D → ℝ}, Test K Φ →
      Integrable (fun ω => Φ u fun x r => Sum.elim B A x r ω) P := fun hΦ =>
    (hΦ.memLp h hu (p := 1) ENNReal.one_ne_top).integrable le_rfl
  have b3 : ∫ ω, max (-J ω) 0 ∂P ≤ t := by
    refine (integral_mono_ae (hin tn) (hFJ2.integrable (by norm_num)).abs ?_).trans hFJ1
    filter_upwards [hF.1] with ω hω
    exact max_le (by linarith [le_abs_self (F ω - J ω)]) (abs_nonneg _)
  have b4 : ∫ ω, max (J ω - 1) 0 ∂P ≤ t := by
    refine (integral_mono_ae (hin tp) (hFJ2.integrable (by norm_num)).abs ?_).trans hFJ1
    filter_upwards [hF.1] with ω hω
    exact max_le (by linarith [neg_abs_le (F ω - J ω)]) (abs_nonneg _)
  -- discrete side
  have h1' := (abs_lt.1 (h1 u hu)).1
  have h2' := (abs_lt.1 (h2 u hu)).2
  have h3' := (abs_lt.1 (h3 u hu)).2
  have h4' := (abs_lt.1 (h4 u hu)).2
  have hfin := rule_lower (α := α) (thr := thr i) (hlaw i) hR hb hbR hα
    ⟨hthr0 i, h5.trans_le (min_le_left _ _)⟩ (hyp i) (hytk i) (hylate i) (Nat.sub_le _ _)
    (ℓ := fun ω => ℓ u (Zd G i ω)) (fun ω => hℓ.nonneg _ _) (Zd_pastDep hG i (ℓ u))
  simp only [hgain] at hfin
  have hkk : G.n i - (G.n i - G.k₁ i) = G.k₁ i := by have := hkle i; omega
  rw [hkk] at hfin
  change _ < E0 (νs i) (fun ω => ℓ u (evP ρ (dpath G bs as i ω)) *
    clip (α + tval L (dpath G bs as i ω))) - ∫ ω, Z ω * clip (J ω) ∂P at h1'
  change E0 (νs i) (fun ω => ℓ u (evP ρ (dpath G bs as i ω)) * ℓ u (evP ρ (dpath G bs as i ω))) -
    ∫ ω, Z ω * Z ω ∂P < 1 at h2'
  change E0 (νs i) (fun ω => max (-(α + tval L (dpath G bs as i ω))) 0) -
    ∫ ω, max (-J ω) 0 ∂P < t at h3'
  change E0 (νs i) (fun ω => max (α + tval L (dpath G bs as i ω) - 1) 0) -
    ∫ ω, max (J ω - 1) 0 ∂P < t at h4'
  simp only [hZ] at h1' h2'
  have hsq : E0 (νs i) (fun ω => ℓ u (Zd G i ω) ^ 2) ≤ Q + 1 := by
    have a1 : ∫ ω, Z ω * Z ω ∂P ≤ Q := (integral_mono (integrable_mul' hZ2 hZ2)
      (integrable_mul' hZ2 hZ2).abs fun ω => le_abs_self _).trans (hQ u hu)
    simp only [sq]; linarith
  have hE1 : E0 (νs i) (fun ω => ℓ u (Zd G i ω)) ≤ √(Q + 1) := by
    refine le_trans (le_of_eq (E0_congr fun ω => ?_)) ((E0_abs_le_sqrt (hlaw i) _).trans
      (Real.sqrt_le_sqrt hsq))
    rw [abs_of_nonneg (hℓ.nonneg _ _)]
  have h5' := h5.trans_le (min_le_right _ _)
  have e1 : √(E0 (νs i) fun ω => ℓ u (Zd G i ω) ^ 2) *
      √(2 * thr i + E0 (νs i) (fun ω => max (-(α + tval L (dpath G bs as i ω))) 0) +
        E0 (νs i) fun ω => max (α + tval L (dpath G bs as i ω) - 1) 0) ≤ √(Q + 1) * √(6 * t) :=
    mul_le_mul (Real.sqrt_le_sqrt hsq) (Real.sqrt_le_sqrt (by linarith)) (Real.sqrt_nonneg _)
      (Real.sqrt_nonneg _)
  have hνi1 : νs i ⟨bst, hbR⟩ ≤ 1 := by
    rw [← (hlaw i).2]; exact Finset.single_le_sum (fun r _ => (hlaw i).1 r) (Finset.mem_univ _)
  have e2 : (1 - νs i ⟨bst, hbR⟩ / 2) ^ G.k₁ i * E0 (νs i) (fun ω => ℓ u (Zd G i ω)) ≤ t := by
    refine le_trans (mul_le_mul (pow_le_pow_left₀ (by linarith) (by linarith) _) hE1
      (E0_nonneg (hlaw i) fun ω => hℓ.nonneg _ _) (pow_nonneg (by linarith) _)) h8.le
  linarith

end MartingalePowerUnknownTickSizesSynthesis
