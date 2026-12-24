/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module


public import MartingalePowerUnknownTickSizesSynthesis.Stakes
public import MartingalePowerUnknownTickSizesSynthesis.Gauss

/-!
# Discrete paths and their Gaussian limit

A grid is a sequence of predictable weights that depend on the signs alone. Weighted sums of two
tick scores form discrete paths. Let the grid satisfy `Grid.OK` and let the scores satisfy `Scores`
with a bound `κ ≥ 0`. This file shows that the characteristic functions of a fixed linear
combination of path values at times in `[0, 1]` converge to those of Brownian motion, and that its
exponential moments stay bounded.
-/

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace MartingalePowerUnknownTickSizesSynthesis

open Filter Topology
open scoped BigOperators Classical NNReal

/-- A function of a sign sequence that depends only on the positions below `p`. -/
def DepBelow (p : ℕ) (F : (ℕ → Bool) → ℝ) : Prop := ∀ x y, (∀ q < p, x q = y q) → F x = F y

variable {R : Finset ℝ}

theorem sig_samePast {m n : ℕ} {t : ℕ} {ω ω' : Rec R m n} (h : SamePast t ω ω') {q : ℕ}
    (hq : q < m + t) : sig ω q = sig ω' q := by
  unfold sig
  split_ifs with h1 h2
  · rw [h.1]
  · rw [h.2 ⟨q - m, h2⟩ (by simp only; omega)]
  · rfl

theorem DepBelow.pastDep {m n p t : ℕ} (hp : p ≤ m + t) {F : (ℕ → Bool) → ℝ} (hF : DepBelow p F) :
    PastDep t fun ω : Rec R m n => F (sig ω) := fun _ _ h =>
  hF _ _ fun _ hq => sig_samePast h (hq.trans_le hp)

theorem DepBelow.mono {p q : ℕ} (hpq : p ≤ q) {F : (ℕ → Bool) → ℝ} (hF : DepBelow p F) :
    DepBelow q F := fun x y h => hF x y fun r hr => h r (hr.trans_le hpq)

/-- A sequence of predictable weights with a time change. -/
structure Grid (D : ℕ) where
  /-- the memories -/
  m : ℕ → ℕ
  /-- the horizons -/
  n : ℕ → ℕ
  /-- no weight before this tick -/
  k₀ : ℕ → ℕ
  /-- no weight on the last ticks, this many -/
  k₁ : ℕ → ℕ
  /-- the weights -/
  c : ℕ → Fin D → ℕ → (ℕ → Bool) → ℝ
  /-- the time change -/
  τ : ℕ → ℝ≥0 → ℕ
  /-- the size of the weights -/
  δ : ℕ → ℝ
  /-- the bound for the total squared weight -/
  C : ℝ

variable {D : ℕ}

/-- The conditions on a grid. The last one is a law of large numbers for the squared weights. -/
structure Grid.OK (R : Finset ℝ) (G : Grid D) : Prop where
  dep : ∀ i j t, DepBelow (G.m i + t) (G.c i j t)
  early : ∀ i j t x, t < G.k₀ i → G.c i j t x = 0
  late : ∀ i j t x, G.n i - G.k₁ i ≤ t → G.c i j t x = 0
  bound : ∀ i j t x, |G.c i j t x| ≤ G.δ i
  δ0 : Tendsto G.δ atTop (𝓝 0)
  energy : ∀ i x N, ∑ t ∈ Finset.range N, ∑ j, G.c i j t x ^ 2 ≤ G.C
  mono : ∀ i, Monotone (G.τ i)
  one : ∀ i, G.τ i 1 = G.n i
  k₁_top : Tendsto G.k₁ atTop atTop
  k_le : ∀ i, G.k₀ i + G.k₁ i ≤ G.n i
  lln : ∀ νs : ℕ → {r // r ∈ R} → ℝ, (∀ i, IsLaw (νs i)) → ∀ s : ℝ≥0, s ≤ 1 → ∀ j j',
    Tendsto (fun i => E0 (νs i) fun ω : Rec R (G.m i) (G.n i) =>
      |∑ t ∈ Finset.range (G.τ i s), G.c i j t (sig ω) * G.c i j' t (sig ω) -
        if j = j' then (s : ℝ) else 0|) atTop (𝓝 0)

/-- A sequence of magnitude laws with two scores that are odd in the sign, bounded, and
asymptotically orthonormal. -/
structure Scores (νs : ℕ → {r // r ∈ R} → ℝ) (b a : ℕ → Tk R → ℝ) (κ : ℝ) : Prop where
  law : ∀ i, IsLaw (νs i)
  oddb : ∀ i r, b i (r, false) = -b i (r, true)
  odda : ∀ i r, a i (r, false) = -a i (r, true)
  bddb : ∀ i e, |b i e| ≤ κ
  bdda : ∀ i e, |a i e| ≤ κ
  limb : Tendsto (fun i => E1 (νs i) fun e => b i e * b i e) atTop (𝓝 1)
  lima : Tendsto (fun i => E1 (νs i) fun e => a i e * a i e) atTop (𝓝 1)
  limba : Tendsto (fun i => E1 (νs i) fun e => b i e * a i e) atTop (𝓝 0)

/-- The coordinate of an index in the doubled family. -/
def crd : Fin D ⊕ Fin D → Fin D := Sum.elim id id

/-- The score attached to an index in the doubled family. -/
def sc (b a : Tk R → ℝ) : Fin D ⊕ Fin D → Tk R → ℝ := Sum.elim (fun _ => b) fun _ => a

/-- The discrete path. -/
def pth (G : Grid D) (b a : ℕ → Tk R → ℝ) (i : ℕ) (x : Fin D ⊕ Fin D) (t : ℝ≥0)
    (ω : Rec R (G.m i) (G.n i)) : ℝ :=
  gains (fun k ω e => G.c i (crd x) k (sig ω) * sc (b i) (a i) x e) (G.τ i t) ω

theorem lsum {κ : Type*} (d : List κ) (f : κ → ℝ) : (d.map f).sum = ∑ y : Fin d.length, f d[y] :=
  (Fin.sum_univ_fun_getElem d f).symm

/-- The stake whose total gain is a linear combination of path values. -/
def linX (G : Grid D) (b a : ℕ → Tk R → ℝ) (i : ℕ) (d : Comb (Fin D ⊕ Fin D)) (k : ℕ)
    (ω : Rec R (G.m i) (G.n i)) (e : Tk R) : ℝ :=
  ∑ y : Fin d.length, d[y].1 * ((if k < G.τ i d[y].2.2 then G.c i (crd d[y].2.1) k (sig ω) else 0) *
    sc (b i) (a i) d[y].2.1 e)

variable {G : Grid D} {νs : ℕ → {r // r ∈ R} → ℝ} {b a : ℕ → Tk R → ℝ} {κ : ℝ}

theorem lin_pth (hG : G.OK R) (i : ℕ) (d : Comb (Fin D ⊕ Fin D)) (hd : ∀ x ∈ d, x.2.2 ≤ 1)
    (ω : Rec R (G.m i) (G.n i)) : lin (pth G b a i) d ω = gains (linX G b a i d) (G.n i) ω := by
  have h1 : ∀ y : Fin d.length, G.τ i d[y].2.2 ≤ G.n i := fun y => by
    rw [← hG.one i]; exact hG.mono i (hd _ (List.getElem_mem _))
  rw [lin, lsum, gains]
  have h2 : ∀ j ∈ Finset.range (G.n i), atk (linX G b a i d) j ω = ∑ y : Fin d.length, d[y].1 *
      (if j < G.τ i d[y].2.2 then atk (fun k ω e => G.c i (crd d[y].2.1) k (sig ω) *
        sc (b i) (a i) d[y].2.1 e) j ω else 0) := fun j hj => by
    have hj' := Finset.mem_range.1 hj
    simp only [atk, hj', dite_true, linX]
    exact Finset.sum_congr rfl fun y _ => by split_ifs <;> simp
  rw [Finset.sum_congr rfl h2, Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← Finset.mul_sum, pth, gains, ← Finset.sum_filter]
  congr 1
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext j; simp only [Finset.mem_range, Finset.mem_filter]
  have := h1 y
  omega

theorem linX_pred (hG : G.OK R) (i : ℕ) (d : Comb (Fin D ⊕ Fin D)) : Pred (linX G b a i d) :=
  fun k e => PastDep.sum fun y _ => fun ω ω' h => by
    have := (hG.dep i (crd d[y].2.1) k).pastDep (R := R) (n := G.n i) (t := k) le_rfl ω ω' h
    simp only at this
    simp only [this]

theorem E1_sc (hs : Scores νs b a κ) (i : ℕ) (x : Fin D ⊕ Fin D) :
    E1 (νs i) (sc (b i) (a i) x) = 0 := by
  rcases x with x | x
  · exact E1_odd (hs.oddb i)
  · exact E1_odd (hs.odda i)

theorem abs_sc_le (hs : Scores νs b a κ) (i : ℕ) (x : Fin D ⊕ Fin D) (e : Tk R) :
    |sc (b i) (a i) x e| ≤ κ := by
  rcases x with x | x
  · exact hs.bddb i e
  · exact hs.bdda i e

theorem linX_mean (hs : Scores νs b a κ) (i : ℕ) (d : Comb (Fin D ⊕ Fin D)) (k : ℕ)
    (ω : Rec R (G.m i) (G.n i)) : E1 (νs i) (linX G b a i d k ω) = 0 := by
  have : linX G b a i d k ω = fun e => ∑ y : Fin d.length, d[y].1 *
      (if k < G.τ i d[y].2.2 then G.c i (crd d[y].2.1) k (sig ω) else 0) *
        sc (b i) (a i) d[y].2.1 e := by
    funext e
    exact Finset.sum_congr rfl fun y _ => by ring
  rw [this, E1_sum]
  exact Finset.sum_eq_zero fun y _ => by rw [E1_mul_left, E1_sc hs, mul_zero]

/-- The total absolute coefficient of a combination. -/
def tot (d : Comb (Fin D ⊕ Fin D)) : ℝ := ∑ y : Fin d.length, |d[y].1|

theorem tot_nonneg (d : Comb (Fin D ⊕ Fin D)) : 0 ≤ tot d := Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem linX_abs_le (hκ : 0 ≤ κ) (hs : Scores νs b a κ) (i : ℕ) (d : Comb (Fin D ⊕ Fin D)) (k : ℕ)
    (ω : Rec R (G.m i) (G.n i)) (e : Tk R) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ j, |G.c i j k (sig ω)| ≤ M) : |linX G b a i d k ω e| ≤ tot d * κ * M := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [tot, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_le_sum fun y _ => ?_
  rw [abs_mul, abs_mul, mul_assoc, mul_comm κ M]
  refine mul_le_mul_of_nonneg_left (mul_le_mul ?_ (abs_sc_le hs i _ e) (abs_nonneg _) hM0)
    (abs_nonneg _)
  split_ifs
  · exact hM _
  · simpa using hM0

theorem linX_qv_le (hG : G.OK R) (hκ : 0 ≤ κ) (hs : Scores νs b a κ) (i : ℕ)
    (d : Comb (Fin D ⊕ Fin D)) (k : ℕ) (ω : Rec R (G.m i) (G.n i)) :
    qv (νs i) (linX G b a i d) k ω ≤ (tot d * κ) ^ 2 * G.C := by
  have h1 : ∀ j ∈ Finset.range k, cvar (νs i) (linX G b a i d) j ω ≤
      (tot d * κ) ^ 2 * ∑ l, G.c i l j (sig ω) ^ 2 := fun j _ => by
    set M := √(∑ l, G.c i l j (sig ω) ^ 2) with hM
    have hS : 0 ≤ ∑ l, G.c i l j (sig ω) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have h2 := E1_mono (hs.law i) (φ := fun e => linX G b a i d j ω e ^ 2)
      (ψ := fun _ => (tot d * κ * M) ^ 2) fun e => by
        rw [← sq_abs]
        refine pow_le_pow_left₀ (abs_nonneg _) (linX_abs_le hκ hs i d j ω e (Real.sqrt_nonneg _)
          fun l => ?_) 2
        rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun l => G.c i l j (sig ω) ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ l))
    rw [E1_const (hs.law i), mul_pow, Real.sq_sqrt hS] at h2
    exact h2
  refine (Finset.sum_le_sum h1).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (hG.energy i _ k) (sq_nonneg _)

/-- The moment matrix of the two scores. -/
def mom (νs : ℕ → {r // r ∈ R} → ℝ) (b a : ℕ → Tk R → ℝ) (i : ℕ) (x y : Fin D ⊕ Fin D) : ℝ :=
  E1 (νs i) fun e => sc (b i) (a i) x e * sc (b i) (a i) y e

/-- Sums of products of weights. -/
def cross (G : Grid D) (i : ℕ) (j j' : Fin D) (N : ℕ) (x : ℕ → Bool) : ℝ :=
  ∑ t ∈ Finset.range N, G.c i j t x * G.c i j' t x

theorem abs_cross_le (hG : G.OK R) (i : ℕ) (j j' : Fin D) (N : ℕ) (x : ℕ → Bool) :
    |cross G i j j' N x| ≤ G.C := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun t _ => ?_).trans
    (hG.energy i x N))
  have h1 := Finset.single_le_sum (f := fun l => G.c i l t x ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ j)
  have h2 := Finset.single_le_sum (f := fun l => G.c i l t x ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ j')
  rw [abs_mul]
  nlinarith [sq_nonneg (|G.c i j t x| - |G.c i j' t x|), sq_abs (G.c i j t x),
    sq_abs (G.c i j' t x)]

theorem linX_qv_eq (hG : G.OK R) (i : ℕ) (d : Comb (Fin D ⊕ Fin D)) (hd : ∀ x ∈ d, x.2.2 ≤ 1)
    (ω : Rec R (G.m i) (G.n i)) : qv (νs i) (linX G b a i d) (G.n i) ω =
    ∑ y : Fin d.length, ∑ z : Fin d.length, d[y].1 * d[z].1 * (mom νs b a i d[y].2.1 d[z].2.1 *
      cross G i (crd d[y].2.1) (crd d[z].2.1) (G.τ i (min d[y].2.2 d[z].2.2)) (sig ω)) := by
  have h1 : ∀ j, cvar (νs i) (linX G b a i d) j ω = ∑ y : Fin d.length, ∑ z : Fin d.length,
      d[y].1 * d[z].1 * (mom νs b a i d[y].2.1 d[z].2.1 *
        if j < G.τ i (min d[y].2.2 d[z].2.2) then
          G.c i (crd d[y].2.1) j (sig ω) * G.c i (crd d[z].2.1) j (sig ω) else 0) := fun j => by
    have h2 : (fun e => linX G b a i d j ω e ^ 2) = fun e => ∑ y : Fin d.length,
        ∑ z : Fin d.length, (d[y].1 * d[z].1 * if j < G.τ i (min d[y].2.2 d[z].2.2) then
          G.c i (crd d[y].2.1) j (sig ω) * G.c i (crd d[z].2.1) j (sig ω) else 0) *
          (sc (b i) (a i) d[y].2.1 e * sc (b i) (a i) d[z].2.1 e) := by
      funext e
      rw [sq, linX, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => ?_
      have h3 : j < G.τ i (min d[y].2.2 d[z].2.2) ↔ j < G.τ i d[y].2.2 ∧ j < G.τ i d[z].2.2 := by
        rw [(hG.mono i).map_min]; exact lt_min_iff
      simp only [h3]
      by_cases h4 : j < G.τ i d[y].2.2 <;> by_cases h5 : j < G.τ i d[z].2.2 <;>
        simp only [h4, h5, ite_true, ite_false, and_self, and_true, and_false, false_and] <;> ring
    rw [cvar, h2, E1_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [E1_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [E1_mul_left, mom]; ring
  rw [qv, Finset.sum_congr rfl fun j _ => h1 j, Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [← Finset.mul_sum, ← Finset.mul_sum, cross, ← Finset.sum_filter]
  congr 2
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext j; simp only [Finset.mem_range, Finset.mem_filter]
  have h1 : G.τ i (min d[y].2.2 d[z].2.2) ≤ G.n i := by
    rw [← hG.one i]
    exact hG.mono i ((min_le_left _ _).trans (hd _ (List.getElem_mem _)))
  omega

theorem mom_lim (hs : Scores νs b a κ) (x y : Fin D ⊕ Fin D) :
    Tendsto (fun i => mom νs b a i x y) atTop (𝓝 (if x.isLeft = y.isLeft then 1 else 0)) := by
  rcases x with x | x <;> rcases y with y | y
  · simpa [mom, sc] using hs.limb
  · simpa [mom, sc] using hs.limba
  · have : ∀ i, (E1 (νs i) fun e => a i e * b i e) = E1 (νs i) fun e => b i e * a i e := fun i => by
      congr 1; funext e; ring
    simpa [mom, sc, this] using hs.limba
  · simpa [mom, sc] using hs.lima

/-- The conditional variances converge to the Brownian covariance. -/
theorem linX_qv_lim (hG : G.OK R) (hs : Scores νs b a κ) (d : Comb (Fin D ⊕ Fin D))
    (hd : ∀ x ∈ d, x.2.2 ≤ 1) :
    Tendsto (fun i => E0 (νs i) fun ω => |qv (νs i) (linX G b a i d) (G.n i) ω - covC d d|)
      atTop (𝓝 0) := by
  have hterm : ∀ y z : Fin d.length, Tendsto (fun i => |d[y].1 * d[z].1| *
      (|mom νs b a i d[y].2.1 d[z].2.1 - if d[y].2.1.isLeft = d[z].2.1.isLeft then 1 else 0| * G.C +
        E0 (νs i) fun ω : Rec R (G.m i) (G.n i) =>
          |cross G i (crd d[y].2.1) (crd d[z].2.1) (G.τ i (min d[y].2.2 d[z].2.2)) (sig ω) -
            if crd d[y].2.1 = crd d[z].2.1 then ((min d[y].2.2 d[z].2.2 : ℝ≥0) : ℝ) else 0|))
      atTop (𝓝 0) := fun y z => by
    have h1 := ((tendsto_iff_norm_sub_tendsto_zero.1 (mom_lim (νs := νs) hs d[y].2.1 d[z].2.1)).mul_const
      G.C).add (hG.lln νs hs.law (min d[y].2.2 d[z].2.2)
        ((min_le_left _ _).trans (hd _ (List.getElem_mem _))) (crd d[y].2.1) (crd d[z].2.1))
    simpa [cross] using h1.const_mul |d[y].1 * d[z].1|
  have hsum := tendsto_finsetSum Finset.univ fun y _ => tendsto_finsetSum Finset.univ fun z _ =>
    hterm y z
  simp only [Finset.sum_const_zero] at hsum
  refine squeeze_zero (fun i => E0_nonneg (hs.law i) fun ω => abs_nonneg _) (fun i => ?_) hsum
  have hcov : covC d d = ∑ y : Fin d.length, ∑ z : Fin d.length, d[y].1 * d[z].1 *
      ((if d[y].2.1.isLeft = d[z].2.1.isLeft then (1 : ℝ) else 0) *
        if crd d[y].2.1 = crd d[z].2.1 then ((min d[y].2.2 d[z].2.2 : ℝ≥0) : ℝ) else 0) := by
    rw [covC, lsum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [lsum]
    refine Finset.sum_congr rfl fun z _ => ?_
    congr 1
    generalize d[y].2.1 = x
    generalize d[z].2.1 = x'
    rcases x with x | x <;> rcases x' with x' | x' <;> simp [crd]
  have hpt : ∀ ω, |qv (νs i) (linX G b a i d) (G.n i) ω - covC d d| ≤ ∑ y : Fin d.length,
      ∑ z : Fin d.length, |d[y].1 * d[z].1| *
      (|mom νs b a i d[y].2.1 d[z].2.1 - if d[y].2.1.isLeft = d[z].2.1.isLeft then 1 else 0| * G.C +
        |cross G i (crd d[y].2.1) (crd d[z].2.1) (G.τ i (min d[y].2.2 d[z].2.2)) (sig ω) -
          if crd d[y].2.1 = crd d[z].2.1 then ((min d[y].2.2 d[z].2.2 : ℝ≥0) : ℝ) else 0|) :=
    fun ω => by
      rw [linX_qv_eq hG i d hd, hcov, ← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ => ?_)
      rw [← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun z _ => ?_)
      rw [← mul_sub, abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      set p : ℝ := if d[y].2.1.isLeft = d[z].2.1.isLeft then 1 else 0 with hp
      have hp1 : |p| ≤ 1 := by rw [hp]; split_ifs <;> simp
      set M := mom νs b a i d[y].2.1 d[z].2.1
      have hA := abs_cross_le hG i (crd d[y].2.1) (crd d[z].2.1) (G.τ i (min d[y].2.2 d[z].2.2))
        (sig ω)
      set A := cross G i (crd d[y].2.1) (crd d[z].2.1) (G.τ i (min d[y].2.2 d[z].2.2)) (sig ω)
      set u : ℝ := if crd d[y].2.1 = crd d[z].2.1 then ((min d[y].2.2 d[z].2.2 : ℝ≥0) : ℝ) else 0
      have e1 : M * A - p * u = (M - p) * A + p * (A - u) := by ring
      rw [e1]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul]; exact mul_le_mul_of_nonneg_left hA (abs_nonneg _)
      · rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) hp1
  refine (E0_mono (hs.law i) hpt).trans (le_of_eq ?_)
  rw [E0_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [E0_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [E0_mul_left, E0_add, E0_const (hs.law i)]

/-- Characteristic functions of combinations of path values converge. -/
theorem cos_lim (hG : G.OK R) (hκ : 0 ≤ κ) (hs : Scores νs b a κ) (d : Comb (Fin D ⊕ Fin D))
    (hd : ∀ x ∈ d, x.2.2 ≤ 1) (φ : ℝ) :
    Tendsto (fun i => E0 (νs i) fun ω => Real.cos (φ + lin (pth G b a i) d ω)) atTop
      (𝓝 (Real.cos φ * Real.exp (-(covC d d / 2)))) := by
  set Q := (tot d * κ) ^ 2 * G.C with hQ
  set v := covC d d with hv
  have hη : Tendsto (fun i => tot d * κ * |G.δ i|) atTop (𝓝 0) := by
    simpa using hG.δ0.abs.const_mul (tot d * κ)
  have hη1 := hη.eventually_le_const (show (0 : ℝ) < 1 by norm_num)
  set T := Real.exp (max Q v / 2) with hT
  have hb : Tendsto (fun i => Real.exp (-(v / 2)) * (5 * (tot d * κ * |G.δ i|) * (Real.exp (Q / 2) * Q) +
      T * E0 (νs i) fun ω => |qv (νs i) (linX G b a i d) (G.n i) ω - v|)) atTop (𝓝 0) := by
    have h1 := (((hη.const_mul 5).mul_const (Real.exp (Q / 2) * Q)).add
      ((linX_qv_lim hG hs d hd).const_mul T)).const_mul (Real.exp (-(v / 2)))
    simpa using h1
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun i => norm_nonneg _) (hη1.mono fun i hi => ?_) hb
  have hX := linX_pred (b := b) (a := a) hG i d
  have hq : ∀ ω, qv (νs i) (linX G b a i d) (G.n i) ω ≤ Q := linX_qv_le hG hκ hs i d (G.n i)
  have hη0 : 0 ≤ tot d * κ * |G.δ i| :=
    mul_nonneg (mul_nonneg (tot_nonneg d) hκ) (abs_nonneg _)
  have h1 := E0_cos_gains (hs.law i) hX (linX_mean hs i d) hη0 hi
    (fun j ω e => linX_abs_le hκ hs i d j ω e (abs_nonneg _) fun l =>
      (hG.bound i l j _).trans (le_abs_self _)) hq φ
  have h2 : ∀ ω, |Real.cos (φ + gains (linX G b a i d) (G.n i) ω) * Real.exp (v / 2) -
      Real.cos (φ + gains (linX G b a i d) (G.n i) ω) *
        Real.exp (qv (νs i) (linX G b a i d) (G.n i) ω / 2)| ≤
      T * |qv (νs i) (linX G b a i d) (G.n i) ω - v| := fun ω => by
    set q := qv (νs i) (linX G b a i d) (G.n i) ω
    have hqω : q ≤ Q := hq ω
    have hexp : ∀ x y : ℝ, x ≤ y → y ≤ max Q v / 2 →
        Real.exp y - Real.exp x ≤ T * (y - x) := fun x y hxy hy => by
      have h3 := Real.add_one_le_exp (x - y)
      have h4 : Real.exp x = Real.exp y * Real.exp (x - y) := by rw [← Real.exp_add]; ring_nf
      have h5 : Real.exp y ≤ T := Real.exp_le_exp.2 hy
      rw [h4]
      nlinarith [Real.exp_pos y]
    have h6 : |Real.exp (v / 2) - Real.exp (q / 2)| ≤ T * |q - v| := by
      have hT0 : 0 < T := Real.exp_pos _
      rcases le_total q v with h | h
      · have h7 := hexp (q / 2) (v / 2) (by linarith) (by linarith [le_max_right Q v])
        have h8 : Real.exp (q / 2) ≤ Real.exp (v / 2) := Real.exp_le_exp.2 (by linarith)
        rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]
        nlinarith [mul_nonneg hT0.le (sub_nonneg.2 h)]
      · have h7 := hexp (v / 2) (q / 2) (by linarith) (by linarith [le_max_left Q v])
        have h8 : Real.exp (v / 2) ≤ Real.exp (q / 2) := Real.exp_le_exp.2 (by linarith)
        rw [abs_of_nonpos (by linarith), abs_of_nonneg (by linarith)]
        nlinarith [mul_nonneg hT0.le (sub_nonneg.2 h)]
    rw [← mul_sub, abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)).trans h6
  have h3 := (E0_abs_le (hs.law i) _).trans (E0_mono (hs.law i) h2)
  rw [E0_mul_left, E0_sub, E0_mul_right] at h3
  have e1 : E0 (νs i) (fun ω => Real.cos (φ + lin (pth G b a i) d ω)) =
      E0 (νs i) fun ω => Real.cos (φ + gains (linX G b a i d) (G.n i) ω) :=
    E0_congr fun ω => by rw [lin_pth hG i d hd]
  rw [e1, Real.norm_eq_abs]
  set x := E0 (νs i) fun ω => Real.cos (φ + gains (linX G b a i d) (G.n i) ω)
  have hE : Real.exp (-(v / 2)) * Real.exp (v / 2) = 1 := by rw [← Real.exp_add]; simp
  have e2 : x - Real.cos φ * Real.exp (-(v / 2)) =
      Real.exp (-(v / 2)) * (x * Real.exp (v / 2) - Real.cos φ) := by linear_combination -x * hE
  rw [e2, abs_mul, abs_of_pos (Real.exp_pos _)]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  have h4 := abs_sub_le (x * Real.exp (v / 2)) (E0 (νs i) fun ω =>
    Real.cos (φ + gains (linX G b a i d) (G.n i) ω) *
      Real.exp (qv (νs i) (linX G b a i d) (G.n i) ω / 2)) (Real.cos φ)
  linarith

/-- Exponential moments of combinations of path values stay bounded. -/
theorem exp_bdd (hG : G.OK R) (hκ : 0 ≤ κ) (hs : Scores νs b a κ) (d : Comb (Fin D ⊕ Fin D))
    (hd : ∀ x ∈ d, x.2.2 ≤ 1) : ∀ᶠ i in atTop,
    E0 (νs i) (fun ω => Real.exp (lin (pth G b a i) d ω)) ≤ Real.exp ((tot d * κ) ^ 2 * G.C) := by
  have hη : Tendsto (fun i => tot d * κ * |G.δ i|) atTop (𝓝 0) := by
    simpa using hG.δ0.abs.const_mul (tot d * κ)
  filter_upwards [hη.eventually_le_const (show (0 : ℝ) < 1 by norm_num)] with i hi
  have h1 := E0_exp_gains_le (hs.law i) (linX_pred (b := b) (a := a) hG i d) (linX_mean hs i d)
    (fun j ω e => (linX_abs_le hκ hs i d j ω e (abs_nonneg _) fun l =>
      (hG.bound i l j _).trans (le_abs_self _)).trans hi) (linX_qv_le hG hκ hs i d (G.n i))
  refine le_trans (le_of_eq (E0_congr fun ω => ?_)) h1
  rw [lin_pth hG i d hd]

end MartingalePowerUnknownTickSizesSynthesis
