/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module


public import MartingalePowerUnknownTickSizesSynthesis.PathLimit
public import MartingalePowerUnknownTickSizesSynthesis.ItoChar

/-!
# Trigonometric integrals along discrete paths

An elementary integral with trigonometric integrands is a finite list of terms. If the grid
satisfies `Grid.OK` and all integrators use the same score, its value along a discrete path is a sum
of predictable stakes on that score.
-/

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace MartingalePowerUnknownTickSizesSynthesis

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators Classical NNReal ENNReal

variable {D : ℕ}

/-- One term `w cos(φ + c) (x_b - x_a)` of a trigonometric integral. -/
structure Trm (D : ℕ) where
  /-- the coefficient -/
  w : ℝ
  /-- the combination of path values inside the cosine -/
  c : Comb (Fin D ⊕ Fin D)
  /-- the phase -/
  φ : ℝ
  /-- the integrator -/
  x : Fin D ⊕ Fin D
  /-- the left end -/
  a : ℝ≥0
  /-- the right end -/
  b : ℝ≥0

/-- A term is valid when its integrand is decided at the left end and its integrator is in `S`. -/
def Trm.OK (S : Set (Fin D ⊕ Fin D)) (T : Trm D) : Prop :=
  T.x ∈ S ∧ T.a ≤ T.b ∧ T.b ≤ 1 ∧ ∀ y ∈ T.c, y.2.2 ≤ T.a

/-- A combination of values of a path. -/
def lp (c : Comb (Fin D ⊕ Fin D)) (p : Path D) : ℝ := (c.map fun y => y.1 * p y.2.1 y.2.2).sum

/-- The integrand of a term along a path. -/
def Trm.f (T : Trm D) (p : Path D) : ℝ := T.w * Real.cos (T.φ + lp T.c p)

/-- The value of a list of terms along a path. -/
def tval (L : List (Trm D)) (p : Path D) : ℝ :=
  (L.map fun T => T.f p * (p T.x T.b - p T.x T.a)).sum

theorem lp_eq {Ω : Type*} (W : Fin D ⊕ Fin D → ℝ≥0 → Ω → ℝ) (c : Comb (Fin D ⊕ Fin D)) (ω : Ω) :
    lp c (fun x r => W x r ω) = lin W c ω := rfl

theorem tval_append (L L' : List (Trm D)) (p : Path D) : tval (L ++ L') p = tval L p + tval L' p := by
  simp [tval]

theorem exists_terms {Ω : Type*} {W : Fin D ⊕ Fin D → ℝ≥0 → Ω → ℝ} {S : Set (Fin D ⊕ Fin D)}
    {I : Ω → ℝ} (hI : I ∈ trigSpan W S) :
    ∃ L : List (Trm D), (∀ T ∈ L, T.OK S) ∧ ∀ ω, I ω = tval L fun x r => W x r ω := by
  unfold trigSpan at hI
  induction hI using Submodule.span_induction with
  | mem I h =>
    obtain ⟨c, φ, i, a, b, hi, hab, hb, hc, rfl⟩ := h
    exact ⟨[⟨1, c, φ, i, a, b⟩], fun T hT => by
        rw [List.mem_singleton.1 hT]; exact ⟨hi, hab, hb, hc⟩,
      fun ω => by simp [tval, Trm.f, lp_eq]⟩
  | zero => exact ⟨[], by simp, fun ω => by simp [tval]⟩
  | add I J _ _ ihI ihJ =>
    obtain ⟨L, h1, h2⟩ := ihI
    obtain ⟨L', h1', h2'⟩ := ihJ
    refine ⟨L ++ L', fun T hT => (List.mem_append.1 hT).elim (h1 T) (h1' T), fun ω => ?_⟩
    rw [tval_append, Pi.add_apply, h2, h2']
  | smul r I _ ihI =>
    obtain ⟨L, h1, h2⟩ := ihI
    refine ⟨L.map fun T => { T with w := r * T.w }, fun T hT => ?_, fun ω => ?_⟩
    · obtain ⟨T', hT', rfl⟩ := List.mem_map.1 hT
      exact h1 T' hT'
    · rw [Pi.smul_apply, h2, smul_eq_mul, tval, tval, List.map_map, ← List.sum_map_mul_left]
      congr 1
      refine List.map_congr_left fun T _ => ?_
      simp only [Function.comp, Trm.f]; ring

theorem test_lp {K : Set ℝ} (c : Comb (Fin D ⊕ Fin D)) (hc : ∀ y ∈ c, y.2.2 ≤ 1) :
    Test K fun _ p => lp c p :=
  Test.list_sum c (fun y _ p => y.1 * p y.2.1 y.2.2) fun y hy =>
    (Test.coord y.2.1 (hc y hy)).const_mul y.1

/-- Trigonometric integrals are admissible functionals. -/
theorem test_tval {K : Set ℝ} {S : Set (Fin D ⊕ Fin D)} (L : List (Trm D)) (hL : ∀ T ∈ L, T.OK S) :
    Test K fun _ p => tval L p := by
  refine Test.list_sum L (fun T _ p => T.f p * (p T.x T.b - p T.x T.a)) fun T hT => ?_
  obtain ⟨-, hab, hb, hc⟩ := hL T hT
  refine Test.mul ?_ ((Test.coord T.x hb).sub (Test.coord T.x (hab.trans hb)))
  exact (test_lp T.c fun y hy => (hc y hy).trans (hab.trans hb)).map
    (g := fun x => T.w * Real.cos (T.φ + x)) (by fun_prop) (abs_nonneg T.w) fun x => by
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_left ((Real.abs_cos_le_one _).trans ?_) (abs_nonneg _)
      linarith [abs_nonneg x]

variable {R : Finset ℝ} {G : Grid D} {b a : ℕ → Tk R → ℝ}

/-- The discrete path of a record. -/
abbrev dpath (G : Grid D) (b a : ℕ → Tk R → ℝ) (i : ℕ) (ω : Rec R (G.m i) (G.n i)) : Path D :=
  fun x r => pth G b a i x r ω

/-- The stake of a list of terms on tick `k`. -/
def lstk (G : Grid D) (b a : ℕ → Tk R → ℝ) (i : ℕ) (L : List (Trm D)) (k : ℕ)
    (ω : Rec R (G.m i) (G.n i)) : ℝ :=
  (L.map fun T => if G.τ i T.a ≤ k ∧ k < G.τ i T.b then
    T.f (dpath G b a i ω) * G.c i (crd T.x) k (sig ω) else 0).sum

theorem pth_pastDep (hG : G.OK R) (i : ℕ) (x : Fin D ⊕ Fin D) (t : ℝ≥0) :
    PastDep (G.τ i t) (pth G b a i x t) :=
  gains_pastDep (fun j e ω ω' h => by
    have := (hG.dep i (crd x) j).pastDep (R := R) (n := G.n i) (t := j) le_rfl ω ω' h
    simp only at this
    simp only [this]) _

theorem list_sum_congr {κ : Type*} {l : List κ} {f g : κ → ℝ} (h : ∀ x ∈ l, f x = g x) :
    (l.map f).sum = (l.map g).sum := by rw [List.map_congr_left h]

theorem lstk_pastDep (hG : G.OK R) (i : ℕ) {S : Set (Fin D ⊕ Fin D)} {L : List (Trm D)}
    (hL : ∀ T ∈ L, T.OK S) (k : ℕ) : PastDep k (lstk G b a i L k) := fun ω ω' h => by
  refine list_sum_congr fun T hT => ?_
  by_cases hk : G.τ i T.a ≤ k ∧ k < G.τ i T.b
  · rw [ite_eq_left hk, ite_eq_left hk]
    have h1 := (hG.dep i (crd T.x) k).pastDep (R := R) (n := G.n i) (t := k) le_rfl ω ω' h
    simp only at h1
    have h2 : lp T.c (dpath G b a i ω) = lp T.c (dpath G b a i ω') :=
      list_sum_congr fun y hy => by
        rw [dpath, dpath, ((pth_pastDep (b := b) (a := a) hG i y.2.1 y.2.2).mono
          ((hG.mono i ((hL T hT).2.2.2 y hy)).trans hk.1)) ω ω' h]
    rw [h1, Trm.f, Trm.f, h2]
  · rw [ite_eq_right hk, ite_eq_right hk]

/-- The total absolute coefficient of a list of terms. -/
def wt (L : List (Trm D)) : ℝ := (L.map fun T => |T.w|).sum

theorem wt_nonneg (L : List (Trm D)) : 0 ≤ wt L :=
  List.sum_nonneg fun x hx => by obtain ⟨T, -, rfl⟩ := List.mem_map.1 hx; exact abs_nonneg _

theorem abs_list_sum_le {κ : Type*} (l : List κ) (f : κ → ℝ) :
    |(l.map f).sum| ≤ (l.map fun x => |f x|).sum := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (abs_add_le _ _).trans (add_le_add_right ih _)

theorem lstk_abs_le (hG : G.OK R) (i : ℕ) (L : List (Trm D)) (k : ℕ) (ω : Rec R (G.m i) (G.n i)) :
    |lstk G b a i L k ω| ≤ wt L * |G.δ i| := by
  refine (abs_list_sum_le _ _).trans ?_
  rw [wt, ← List.sum_map_mul_right]
  refine List.sum_le_sum fun T _ => ?_
  split_ifs
  · rw [abs_mul, Trm.f, abs_mul]
    refine mul_le_mul (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _))
      ((hG.bound i _ k _).trans (le_abs_self _)) (abs_nonneg _) (abs_nonneg _)
  · rw [abs_zero]; positivity

theorem lstk_zero {i k : ℕ} (hk : ∀ j x, G.c i j k x = 0) (L : List (Trm D))
    (ω : Rec R (G.m i) (G.n i)) : lstk G b a i L k ω = 0 := by
  unfold lstk
  simp [hk]

/-- If all integrators in `S` use the score `s`, a trigonometric integral along a discrete path is a
sum of stakes on `s`. -/
theorem tval_dpath (hG : G.OK R) (i : ℕ) {S : Set (Fin D ⊕ Fin D)} {s : Tk R → ℝ}
    (hs : ∀ x ∈ S, sc (b i) (a i) x = s) {L : List (Trm D)} (hL : ∀ T ∈ L, T.OK S)
    (ω : Rec R (G.m i) (G.n i)) : tval L (dpath G b a i ω) =
      ∑ k ∈ Finset.range (G.n i), lstk G b a i L k ω * atk (fun _ _ e => s e) k ω := by
  induction L with
  | nil => simp [tval, lstk]
  | cons T L ih =>
    have hT := hL T List.mem_cons_self
    have h1 : ∀ k, lstk G b a i (T :: L) k ω = (if G.τ i T.a ≤ k ∧ k < G.τ i T.b then
        T.f (dpath G b a i ω) * G.c i (crd T.x) k (sig ω) else 0) + lstk G b a i L k ω :=
      fun k => by simp [lstk]
    simp only [h1, add_mul, Finset.sum_add_distrib]
    rw [← ih fun T' hT' => hL T' (List.mem_cons_of_mem _ hT')]
    have h2 : tval (T :: L) (dpath G b a i ω) = T.f (dpath G b a i ω) *
        (pth G b a i T.x T.b ω - pth G b a i T.x T.a ω) + tval L (dpath G b a i ω) := by
      simp [tval]
    rw [h2]
    congr 1
    have hab : G.τ i T.a ≤ G.τ i T.b := hG.mono i hT.2.1
    have hbn : G.τ i T.b ≤ G.n i := by rw [← hG.one i]; exact hG.mono i hT.2.2.1
    have h3 : pth G b a i T.x T.b ω - pth G b a i T.x T.a ω =
        ∑ k ∈ Finset.Ico (G.τ i T.a) (G.τ i T.b), G.c i (crd T.x) k (sig ω) *
          atk (fun _ _ e => s e) k ω := by
      rw [pth, pth, gains, gains, ← Finset.sum_Ico_eq_sub _ hab]
      refine Finset.sum_congr rfl fun k _ => ?_
      unfold atk
      split_ifs
      · rw [hs _ hT.1]
      · rw [mul_zero]
    rw [h3, Finset.mul_sum]
    have h4 : Finset.Ico (G.τ i T.a) (G.τ i T.b) =
        (Finset.range (G.n i)).filter fun k => G.τ i T.a ≤ k ∧ k < G.τ i T.b := by
      ext k; simp only [Finset.mem_Ico, Finset.mem_filter, Finset.mem_range]; omega
    rw [h4, Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs <;> ring

end MartingalePowerUnknownTickSizesSynthesis
