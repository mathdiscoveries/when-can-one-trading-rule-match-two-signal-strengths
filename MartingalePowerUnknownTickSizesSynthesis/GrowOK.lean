/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module


public import MartingalePowerUnknownTickSizesSynthesis.GrowGrid
public import MartingalePowerUnknownTickSizesSynthesis.LRform
public import MartingalePowerUnknownTickSizesSynthesis.Up

/-!
# The growing-memory grid satisfies the grid axioms
-/

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace MartingalePowerUnknownTickSizesSynthesis

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators Classical NNReal

/-- The limit of a weight of the evidence along a grid. -/
theorem Zd_lim {D : ℕ} {R : Finset ℝ} {G : Grid D} {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {B A : Fin D → ℝ≥0 → Ω → ℝ} (hG : G.OK R) (hR : ∀ r ∈ R, 0 < r)
    (hcard : 2 ≤ R.card) {ν : {r // r ∈ R} → ℝ} (hν : FullLaw ν)
    (h : IsBrownianFamily (Sum.elim B A) P) {K : Set ℝ} (hK : IsCompact K)
    {ℓ : ℝ → (Fin D → ℝ) → ℝ} (hℓ : Wgt K ℓ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in atTop, ∀ u ∈ K, |E0 ν (fun ω : Rec R (G.m i) (G.n i) => ℓ u (Zd G i ω)) -
      ∫ ω, ℓ u (evid B A (ratio ν) 1 ω) ∂P| < ε := by
  obtain ⟨κ, hκ, hs⟩ := exists_scores (νs := fun _ => ν) (bs := fun _ => bS ν)
    (as := fun _ => aS ν) (fun _ => hν.isLaw) (fun r => tendsto_const_nhds)
    (fun e => tendsto_const_nhds) (fun e => tendsto_const_nhds) (fun _ r => bS_odd ν r)
    (fun _ r => aS_odd ν r) (E1_bb hR hcard hν) (E1_aa hR hcard hν) (E1_ba hR hcard hν)
  have hZd : ∀ i (ω : Rec R (G.m i) (G.n i)),
      evP (ratio ν) (dpath G (fun _ => bS ν) (fun _ => aS ν) i ω) = Zd G i ω := fun i ω =>
    Zd_eq hG (sgn_split hR hcard hν) ω
  refine (limit_unif hG hκ hs h hK (hℓ.test (ratio ν)) ε hε).mono fun i hi u hu => ?_
  have h2 := hi u hu
  change |E0 ν (fun ω => ℓ u (evP (ratio ν) (dpath G (fun _ => bS ν) (fun _ => aS ν) i ω))) -
    ∫ ω, ℓ u (evid B A (ratio ν) 1 ω) ∂P| < ε at h2
  simpa only [hZd] using h2

variable {ms ns : ℕ → ℕ}

/-- The grid of the growing-memory regime. -/
def gG (ms ns : ℕ → ℕ) : Grid 1 where
  m := ms
  n := ns
  k₀ i := kk (ns i)
  k₁ i := kk (ns i)
  c i _ t := gw (ms i) (ns i) t
  τ i s := ⌊√(s : ℝ) * ns i⌋₊
  δ i := gδ (pairs (ms i) (ns i))
  C := 2

theorem gw_sum (m n N : ℕ) (hN : N ≤ n) (hH : 0 < pairs m n) (x : ℕ → Bool) :
    |∑ t ∈ Finset.range N, gw m n t x ^ 2 - mQ m N x / pairs m n| ≤ drp m n x / pairs m n := by
  have e : ∀ t, gw m n t x ^ 2 = mU m t x ^ 2 / pairs m n -
      (if keep m n t x then 0 else mU m t x ^ 2) / pairs m n := fun t => by
    unfold gw
    split_ifs
    · rw [div_pow, Real.sq_sqrt hH.le]; simp
    · simp
  rw [Finset.sum_congr rfl fun t _ => e t, Finset.sum_sub_distrib, ← Finset.sum_div,
    ← Finset.sum_div, mQ, sub_sub_cancel_left, abs_neg, abs_of_nonneg (div_nonneg
      (Finset.sum_nonneg fun _ _ => by split_ifs; exacts [le_rfl, sq_nonneg _]) hH.le)]
  gcongr
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hN) fun _ _ _ => by
    split_ifs; exacts [le_rfl, sq_nonneg _]

theorem floor_ratio (h : Tendsto ns atTop atTop) {s : ℝ} (hs : 0 ≤ s) :
    Tendsto (fun i => (⌊√s * ns i⌋₊ : ℝ) * ((⌊√s * ns i⌋₊ : ℝ) - 1) / ((ns i : ℝ) * (ns i - 1)))
      atTop (𝓝 s) := by
  have hn : Tendsto (fun i => (ns i : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp h
  have h1 : Tendsto (fun i => (⌊√s * ns i⌋₊ : ℝ) / ns i) atTop (𝓝 √s) :=
    (tendsto_nat_floor_mul_div_atTop (Real.sqrt_nonneg s)).comp hn
  have h2 : Tendsto (fun i => 1 / (ns i : ℝ)) atTop (𝓝 0) := by
    simp only [one_div]; exact tendsto_inv_atTop_zero.comp hn
  have h3 := (h1.mul (h1.sub h2)).div (h2.const_sub 1) (by norm_num)
  have e : √s * (√s - 0) / (1 - 0) = s := by
    rw [sub_zero, sub_zero, div_one, Real.mul_self_sqrt hs]
  rw [e] at h3
  refine h3.congr' ?_
  filter_upwards [h.eventually_ge_atTop 2] with i hi
  have : (2 : ℝ) ≤ ns i := by exact_mod_cast hi
  have a1 : (ns i : ℝ) ≠ 0 := by linarith
  have a2 : (ns i : ℝ) - 1 ≠ 0 := by linarith
  simp only [Pi.div_apply]
  field_simp

theorem gδ_lim (h : Reg ms ns) : Tendsto (fun i => gδ (pairs (ms i) (ns i))) atTop (𝓝 0) := by
  have := h.h_lim.sqrt.sqrt
  rw [Real.sqrt_zero, Real.sqrt_zero] at this
  exact this

/-- The growing-memory grid is a grid. -/
theorem gG_ok (h : Reg ms ns) (R : Finset ℝ) : (gG ms ns).OK R where
  dep i j t := gw_dep _ _ _
  early i j t x ht := by
    have : ¬keep (ms i) (ns i) t x := fun hk => absurd hk.1 (not_le.2 ht)
    exact ite_eq_right this
  late i j t x ht := by
    have : ¬keep (ms i) (ns i) t x := fun hk => absurd hk.2.1 (not_lt.2 ht)
    exact ite_eq_right this
  bound i j t x := gw_bound _ _ _ _
  δ0 := gδ_lim h
  energy i x N := by
    simp only [gG, Fin.sum_univ_one]
    exact gw_energy _ _ x N
  mono i a b hab := by
    have : (a : ℝ) ≤ b := by exact_mod_cast hab
    exact Nat.floor_mono (by gcongr)
  one i := by simp [gG]
  k₁_top := kk_top.comp h.n_top
  k_le i := kk_two _
  lln νs hν s hs j j' := by
    have hjj : j = j' := Subsingleton.elim _ _
    simp only [hjj, ite_true]
    obtain ⟨w, hw, hw2⟩ := drp_small h
    have hfl := floor_ratio h.n_top (NNReal.coe_nonneg s)
    have l3 : Tendsto (fun i => |(⌊√(s : ℝ) * ns i⌋₊ : ℝ) * ((⌊√(s : ℝ) * ns i⌋₊ : ℝ) - 1) /
        ((ns i : ℝ) * (ns i - 1)) - s|) atTop (𝓝 0) := by
      have := (hfl.sub_const (s : ℝ)).abs
      simpa using this
    have lim := (h.lnE_lim.add hw).add l3
    rw [add_zero, add_zero] at lim
    refine squeeze_zero' (Eventually.of_forall fun i => E0_nonneg (hν i) fun _ => abs_nonneg _) ?_ lim
    filter_upwards [h.ev, hw2] with i hi hd
    set N := ⌊√(s : ℝ) * ns i⌋₊ with hN
    have hNn : N ≤ ns i := by
      refine Nat.floor_le_of_le ?_
      have h1 : √(s : ℝ) ≤ 1 := Real.sqrt_le_one.2 (by exact_mod_cast hs)
      exact mul_le_of_le_one_left (Nat.cast_nonneg _) h1
    have hH : 0 < pairs (ms i) (ns i) := pairs_pos hi.2
    have a1 := count_lln (R := R) hi.1 hi.2 (hν i) hNn
    have a2 := hd (hν i)
    have hpt : ∀ x : ℕ → Bool, |∑ t ∈ Finset.range N, gw (ms i) (ns i) t x * gw (ms i) (ns i) t x -
        (s : ℝ)| ≤ (pairs (ms i) (ns i))⁻¹ * |mQ (ms i) N x - N * (N - 1) * (1 / 2) ^ ms i / 2| +
          (pairs (ms i) (ns i))⁻¹ * drp (ms i) (ns i) x +
          |(N : ℝ) * ((N : ℝ) - 1) / ((ns i : ℝ) * (ns i - 1)) - s| := fun x => by
      have b1 := gw_sum (ms i) (ns i) N hNn hH x
      simp only [sq] at b1
      have b2 : (N : ℝ) * ((N : ℝ) - 1) / ((ns i : ℝ) * (ns i - 1)) =
          (pairs (ms i) (ns i))⁻¹ * (N * (N - 1) * (1 / 2) ^ ms i / 2) := by
        have h2 : (2 : ℝ) ≤ ns i := by exact_mod_cast hi.2
        have h3 : (ns i : ℝ) ≠ 0 := by linarith
        have h4 : (ns i : ℝ) - 1 ≠ 0 := by linarith
        rw [pairs_eq]; field_simp
      rw [b2]
      have b3 : (pairs (ms i) (ns i))⁻¹ * |mQ (ms i) N x - N * (N - 1) * (1 / 2) ^ ms i / 2| =
          |mQ (ms i) N x / pairs (ms i) (ns i) -
            (pairs (ms i) (ns i))⁻¹ * (N * (N - 1) * (1 / 2) ^ ms i / 2)| := by
        rw [← abs_of_pos (inv_pos.2 hH), ← abs_mul, abs_of_pos (inv_pos.2 hH)]
        congr 1; ring
      rw [b3, ← div_eq_inv_mul (drp _ _ _)]
      set p := ∑ t ∈ Finset.range N, gw (ms i) (ns i) t x * gw (ms i) (ns i) t x
      set q := mQ (ms i) N x / pairs (ms i) (ns i)
      set r := (pairs (ms i) (ns i))⁻¹ * (N * (N - 1) * (1 / 2) ^ ms i / 2)
      have t1 := abs_sub_le p q s
      have t2 := abs_sub_le q r s
      linarith
    refine (E0_mono (hν i) fun ω => hpt (sig ω)).trans ?_
    rw [E0_add, E0_add, E0_const (hν i), E0_mul_left, E0_mul_left]
    have hHi : 0 < (pairs (ms i) (ns i))⁻¹ := inv_pos.2 hH
    have c1 := mul_le_mul_of_nonneg_left a1 hHi.le
    have c2 := mul_le_mul_of_nonneg_left a2 hHi.le
    have c3 : ∀ y : ℝ, (pairs (ms i) (ns i))⁻¹ * (y * pairs (ms i) (ns i)) = y := fun y => by
      field_simp
    rw [c3] at c1 c2
    exact add_le_add_left (add_le_add c1 c2) _

end MartingalePowerUnknownTickSizesSynthesis
