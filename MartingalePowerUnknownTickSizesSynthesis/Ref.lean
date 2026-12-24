/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module


public import MartingalePowerUnknownTickSizesSynthesis.Defs
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The reference law

Under the reference law the initial signs and all tick signs are fair and independent, and the
magnitudes are independent draws from `ν`. Expectations are finite sums. The main tool is
resampling of one coordinate.
-/

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace MartingalePowerUnknownTickSizesSynthesis

open Filter Topology
open scoped BigOperators Classical NNReal

/-- Resampling one coordinate of a finite product. -/
theorem sum_prod_resample {J E : Type*} [Fintype J] [Fintype E] [DecidableEq J] (μ : E → ℝ)
    (H : (J → E) → ℝ) (t : J) :
    (∑ e, μ e) * ∑ x : J → E, (∏ j, μ (x j)) * H x =
      ∑ x : J → E, (∏ j, μ (x j)) * ∑ e, μ e * H (Function.update x t e) := by
  have hinv : Function.Involutive fun p : (J → E) × E => (Function.update p.1 t p.2, p.1 t) := by
    rintro ⟨x, e⟩
    simp
  have hw : ∀ (x : J → E) (e : E), (∏ j, μ (Function.update x t e j)) * μ (x t) =
      (∏ j, μ (x j)) * μ e := fun x e => by
    rw [← Finset.mul_prod_erase Finset.univ (fun j => μ (Function.update x t e j))
      (Finset.mem_univ t), ← Finset.mul_prod_erase Finset.univ (fun j => μ (x j))
      (Finset.mem_univ t), Function.update_self]
    have : ∏ j ∈ Finset.univ.erase t, μ (Function.update x t e j) =
        ∏ j ∈ Finset.univ.erase t, μ (x j) :=
      Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [this]; ring
  have h1 : ∑ p : (J → E) × E, (∏ j, μ (p.1 j)) * μ p.2 * H (Function.update p.1 t p.2) =
      ∑ p : (J → E) × E, (∏ j, μ (p.1 j)) * μ p.2 * H p.1 := by
    refine Fintype.sum_equiv hinv.toPerm _ _ fun p => ?_
    simp only [Function.Involutive.coe_toPerm]
    rw [hw]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at h1
  calc _ = ∑ x : J → E, ∑ e, (∏ j, μ (x j)) * μ e * H x := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun e _ => by ring
    _ = _ := h1.symm
    _ = _ := Finset.sum_congr rfl fun x _ => by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun e _ => by ring

variable {R : Finset ℝ} {m n : ℕ}

/-- A probability law on the magnitudes. -/
def IsLaw (ν : {r // r ∈ R} → ℝ) : Prop := (∀ r, 0 ≤ ν r) ∧ ∑ r, ν r = 1

theorem FullLaw.isLaw {ν : {r // r ∈ R} → ℝ} (h : FullLaw ν) : IsLaw ν := ⟨fun r => (h.1 r).le, h.2⟩

/-- The weight of a record under the reference law. -/
def p0 (ν : {r // r ∈ R} → ℝ) (ω : Rec R m n) : ℝ :=
  (1 / 2) ^ m * ∏ t, ν (ω.2 t).1 * (1 / 2)

/-- The expectation under the reference law. -/
def E0 (ν : {r // r ∈ R} → ℝ) (f : Rec R m n → ℝ) : ℝ := ∑ ω, p0 ν ω * f ω

/-- The expectation over one tick. -/
def E1 (ν : {r // r ∈ R} → ℝ) (φ : {r // r ∈ R} × Bool → ℝ) : ℝ := ∑ e, ν e.1 * (1 / 2) * φ e

/-- The record with tick `t` replaced. -/
def upd (ω : Rec R m n) (t : Fin n) (e : {r // r ∈ R} × Bool) : Rec R m n :=
  (ω.1, Function.update ω.2 t e)

variable {ν : {r // r ∈ R} → ℝ}

theorem E1_eq (φ : {r // r ∈ R} × Bool → ℝ) :
    E1 ν φ = ∑ r, ν r * ((φ (r, true) + φ (r, false)) / 2) := by
  rw [E1, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Fintype.sum_bool]; ring

theorem E1_one (h : IsLaw ν) : ∑ e : {r // r ∈ R} × Bool, ν e.1 * (1 / 2) = 1 := by
  have := E1_eq (ν := ν) fun _ => 1
  simp only [E1, mul_one] at this
  rw [this]
  refine Eq.trans (Finset.sum_congr rfl fun r _ => ?_) h.2
  ring

theorem E1_const (h : IsLaw ν) (c : ℝ) : E1 ν (fun _ => c) = c := by
  rw [E1, ← Finset.sum_mul, E1_one h, one_mul]

theorem E1_mul_left (c : ℝ) (φ : {r // r ∈ R} × Bool → ℝ) :
    E1 ν (fun e => c * φ e) = c * E1 ν φ := by
  rw [E1, E1, Finset.mul_sum]
  exact Finset.sum_congr rfl fun e _ => by ring

theorem E1_add (φ ψ : {r // r ∈ R} × Bool → ℝ) :
    E1 ν (fun e => φ e + ψ e) = E1 ν φ + E1 ν ψ := by
  rw [E1, E1, E1, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun e _ => by ring

theorem E1_sum {κ : Type*} (s : Finset κ) (φ : κ → {r // r ∈ R} × Bool → ℝ) :
    E1 ν (fun e => ∑ k ∈ s, φ k e) = ∑ k ∈ s, E1 ν (φ k) := by
  simp only [E1, Finset.mul_sum]
  exact Finset.sum_comm

theorem E1_mono (h : IsLaw ν) {φ ψ : {r // r ∈ R} × Bool → ℝ} (hle : ∀ e, φ e ≤ ψ e) :
    E1 ν φ ≤ E1 ν ψ :=
  Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (hle e)
    (mul_nonneg (h.1 _) (by norm_num))

theorem E1_abs_le (h : IsLaw ν) (φ : {r // r ∈ R} × Bool → ℝ) :
    |E1 ν φ| ≤ E1 ν fun e => |φ e| := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl fun e _ => ?_))
  rw [abs_mul, abs_of_nonneg (mul_nonneg (h.1 _) (by norm_num))]

/-- A tick function that is odd in the sign has mean zero. -/
theorem E1_odd {φ : {r // r ∈ R} × Bool → ℝ} (hφ : ∀ r, φ (r, false) = -φ (r, true)) :
    E1 ν φ = 0 := by
  rw [E1_eq]
  exact Finset.sum_eq_zero fun r _ => by rw [hφ]; ring

theorem p0_nonneg (h : IsLaw ν) (ω : Rec R m n) : 0 ≤ p0 ν ω :=
  mul_nonneg (by positivity) (Finset.prod_nonneg fun t _ => mul_nonneg (h.1 _) (by norm_num))

/-- Resampling one tick. -/
theorem E0_resample (h : IsLaw ν) (f : Rec R m n → ℝ) (t : Fin n) :
    E0 ν f = E0 ν fun ω => E1 ν fun e => f (upd ω t e) := by
  simp only [E0, Fintype.sum_prod_type, p0, upd]
  refine Finset.sum_congr rfl fun x _ => ?_
  have := sum_prod_resample (fun e : {r // r ∈ R} × Bool => ν e.1 * (1 / 2)) (fun y => f (x, y)) t
  rw [E1_one h, one_mul] at this
  simp only [mul_assoc ((1 / 2 : ℝ) ^ m), ← Finset.mul_sum] at this ⊢
  rw [this]
  rfl

theorem E0_add (f g : Rec R m n → ℝ) : E0 ν (fun ω => f ω + g ω) = E0 ν f + E0 ν g := by
  rw [E0, E0, E0, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun ω _ => by ring

theorem E0_mul_left (c : ℝ) (f : Rec R m n → ℝ) : E0 ν (fun ω => c * f ω) = c * E0 ν f := by
  rw [E0, E0, Finset.mul_sum]
  exact Finset.sum_congr rfl fun ω _ => by ring

theorem E0_mul_right (c : ℝ) (f : Rec R m n → ℝ) : E0 ν (fun ω => f ω * c) = E0 ν f * c := by
  rw [E0, E0, Finset.sum_mul]
  exact Finset.sum_congr rfl fun ω _ => by ring

theorem E0_sub (f g : Rec R m n → ℝ) : E0 ν (fun ω => f ω - g ω) = E0 ν f - E0 ν g := by
  rw [E0, E0, E0, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun ω _ => by ring

theorem E0_neg (f : Rec R m n → ℝ) : E0 ν (fun ω => -f ω) = -E0 ν f := by
  rw [E0, E0, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun ω _ => by ring

theorem E0_sum {κ : Type*} (s : Finset κ) (f : κ → Rec R m n → ℝ) :
    E0 ν (fun ω => ∑ k ∈ s, f k ω) = ∑ k ∈ s, E0 ν (f k) := by
  simp only [E0, Finset.mul_sum]
  exact Finset.sum_comm

theorem E0_congr {f g : Rec R m n → ℝ} (hfg : ∀ ω, f ω = g ω) : E0 ν f = E0 ν g := by
  rw [funext hfg]

theorem sum_prod_const {J E : Type*} [Fintype J] [DecidableEq J] [Fintype E] (μ : E → ℝ) (hμ : ∑ e, μ e = 1) :
    ∑ x : J → E, ∏ j, μ (x j) = 1 := by
  have := (Finset.prod_univ_sum (fun _ : J => (Finset.univ : Finset E)) fun _ e => μ e).symm
  rw [Fintype.piFinset_univ] at this
  rw [this, hμ]; simp

theorem E0_const (h : IsLaw ν) (c : ℝ) : E0 (m := m) (n := n) ν (fun _ => c) = c := by
  rw [E0, ← Finset.sum_mul]
  have : ∑ ω : Rec R m n, p0 ν ω = 1 := by
    have h1 := sum_prod_const (J := Fin n) (fun e : {r // r ∈ R} × Bool => ν e.1 * (1 / 2))
      (E1_one h)
    rw [Fintype.sum_prod_type]
    have h2 : ∀ x ∈ (Finset.univ : Finset (Fin m → Bool)),
        ∑ y : Fin n → {r // r ∈ R} × Bool, p0 ν (x, y) = (1 / 2 : ℝ) ^ m := fun x _ => by
      simp only [p0]
      rw [← Finset.mul_sum, h1, mul_one]
    rw [Finset.sum_congr rfl h2]
    simp
  rw [this, one_mul]

theorem E0_mono (h : IsLaw ν) {f g : Rec R m n → ℝ} (hle : ∀ ω, f ω ≤ g ω) : E0 ν f ≤ E0 ν g :=
  Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hle ω) (p0_nonneg h ω)

theorem E0_nonneg (h : IsLaw ν) {f : Rec R m n → ℝ} (hf : ∀ ω, 0 ≤ f ω) : 0 ≤ E0 ν f :=
  Finset.sum_nonneg fun ω _ => mul_nonneg (p0_nonneg h ω) (hf ω)

theorem E0_abs_le (h : IsLaw ν) (f : Rec R m n → ℝ) : |E0 ν f| ≤ E0 ν fun ω => |f ω| := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl fun ω _ => ?_))
  rw [abs_mul, abs_of_nonneg (p0_nonneg h ω)]

theorem E0_mul_sq_le (h : IsLaw ν) (f g : Rec R m n → ℝ) :
    E0 ν (fun ω => f ω * g ω) ^ 2 ≤ E0 ν (fun ω => f ω ^ 2) * E0 ν fun ω => g ω ^ 2 := by
  have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun ω => √(p0 ν ω) * f ω)
    fun ω => √(p0 ν ω) * g ω
  have hs : ∀ ω : Rec R m n, √(p0 ν ω) ^ 2 = p0 ν ω := fun ω => Real.sq_sqrt (p0_nonneg h ω)
  simp only [mul_pow, hs] at this
  refine le_trans (le_of_eq ?_) this
  congr 1
  refine Finset.sum_congr rfl fun ω _ => ?_
  calc _ = √(p0 ν ω) ^ 2 * (f ω * g ω) := by rw [hs]
    _ = _ := by ring

theorem E0_mul_le (h : IsLaw ν) (f g : Rec R m n → ℝ) :
    E0 ν (fun ω => f ω * g ω) ≤ √(E0 ν fun ω => f ω ^ 2) * √(E0 ν fun ω => g ω ^ 2) := by
  rw [← Real.sqrt_mul (E0_nonneg h fun ω => sq_nonneg _)]
  exact Real.le_sqrt_of_sq_le (E0_mul_sq_le h f g)

theorem E0_abs_le_sqrt (h : IsLaw ν) (f : Rec R m n → ℝ) :
    E0 ν (fun ω => |f ω|) ≤ √(E0 ν fun ω => f ω ^ 2) := by
  have := E0_mul_le h (fun ω => |f ω|) fun _ => 1
  simpa [E0_const h] using this

/-- The function `g` takes equal values on records that agree before tick `t`. -/
def PastDep (t : ℕ) (g : Rec R m n → ℝ) : Prop := ∀ ω ω', SamePast t ω ω' → g ω = g ω'

theorem samePast_upd (ω : Rec R m n) (t : Fin n) (e : {r // r ∈ R} × Bool) {k : ℕ} (hk : k ≤ t) :
    SamePast k (upd ω t e) ω :=
  ⟨rfl, fun s hs => Function.update_of_ne (fun h => by
    have := congrArg Fin.val h; omega) _ _⟩

theorem PastDep.upd {t : Fin n} {g : Rec R m n → ℝ} {k : ℕ} (hg : PastDep k g) (hk : k ≤ t)
    (ω : Rec R m n) (e : {r // r ∈ R} × Bool) : g (upd ω t e) = g ω :=
  hg _ _ (samePast_upd ω t e hk)

theorem SamePast.mono {k t : ℕ} (hkt : k ≤ t) {ω ω' : Rec R m n} (h : SamePast t ω ω') :
    SamePast k ω ω' := ⟨h.1, fun s hs => h.2 s (hs.trans_le hkt)⟩

theorem PastDep.mono {k t : ℕ} (hkt : k ≤ t) {g : Rec R m n → ℝ} (hg : PastDep k g) :
    PastDep t g := fun ω ω' h => hg ω ω' (h.mono hkt)

@[simp] theorem upd_same (ω : Rec R m n) (t : Fin n) (e : {r // r ∈ R} × Bool) :
    (upd ω t e).2 t = e := Function.update_self _ _ _

/-- A function of the past and the current tick can be averaged over that tick. -/
theorem E0_cond (h : IsLaw ν) (t : Fin n) {g : Rec R m n → ℝ} (hg : PastDep t.val g)
    (φ : {r // r ∈ R} × Bool → ℝ) :
    E0 ν (fun ω => g ω * φ (ω.2 t)) = E0 ν g * E1 ν φ := by
  rw [E0_resample h _ t, ← E0_mul_right]
  refine E0_congr fun ω => ?_
  simp only [upd_same, hg.upd le_rfl, E1_mul_left]

/-! ### The alternative as a density -/

/-- The likelihood ratio of the alternative with noise mean `θ`. -/
def LR (θ : ℝ) (ω : Rec R m n) : ℝ :=
  (1 / 2) ^ (2 ^ m) * ∑ H : (Fin m → Bool) → Bool, ∏ t : Fin n,
    (1 + θ * sgn (H (word ω t)) * sgn (ω.2 t).2)

theorem alt_eq (θ : ℝ) (ν : {r // r ∈ R} → ℝ) (ω : Rec R m n) : alt θ ν ω = p0 ν ω * LR θ ω := by
  rw [alt, LR, p0, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun H _ => ?_
  calc _ = (1 / 2 : ℝ) ^ m * (1 / 2 : ℝ) ^ (2 ^ m) * ((∏ t : Fin n, ν (ω.2 t).1 * (1 / 2)) *
        ∏ t : Fin n, (1 + θ * sgn (H (word ω t)) * sgn (ω.2 t).2)) := by
        rw [← Finset.prod_mul_distrib]
        congr 1
        exact Finset.prod_congr rfl fun t _ => by ring
    _ = _ := by ring

theorem power_eq (θ : ℝ) (ν : {r // r ∈ R} → ℝ) (f : Rec R m n → ℝ) :
    power θ ν f = E0 ν fun ω => LR θ ω * f ω :=
  Finset.sum_congr rfl fun ω _ => by rw [alt_eq, mul_assoc]

/-! ### Null laws -/

theorem samePast_refl (t : ℕ) (ω : Rec R m n) : SamePast t ω ω := ⟨rfl, fun _ _ => rfl⟩

theorem SamePast.symm {t : ℕ} {ω ω' : Rec R m n} (h : SamePast t ω ω') : SamePast t ω' ω :=
  ⟨h.1.symm, fun s hs => (h.2 s hs).symm⟩

theorem SamePast.trans {t : ℕ} {ω ω' ω'' : Rec R m n} (h : SamePast t ω ω')
    (h' : SamePast t ω' ω'') : SamePast t ω ω'' :=
  ⟨h.1.trans h'.1, fun s hs => (h.2 s hs).trans (h'.2 s hs)⟩

/-- Under a null law a stake decided before a tick has mean gain zero. -/
theorem null_gain {Q : Rec R m n → ℝ} (hQ : IsNull Q) (t : Fin n) {y : Rec R m n → ℝ}
    (hy : PastDep t.val y) : ∑ ω, Q ω * (y ω * tick ω t) = 0 := by
  set N : Rec R m n → ℝ := fun ω => ∑ ω', if SamePast t.val ω ω' then (1 : ℝ) else 0 with hN
  have hN0 : ∀ ω, 0 < N ω := fun ω =>
    lt_of_lt_of_le one_pos (by
      have := Finset.single_le_sum (f := fun ω' => if SamePast t.val ω ω' then (1 : ℝ) else 0)
        (fun ω' _ => by split_ifs <;> norm_num) (Finset.mem_univ ω)
      rwa [ite_eq_left (samePast_refl _ _)] at this)
  have hNs : ∀ ω ω', SamePast t.val ω ω' → N ω = N ω' := fun ω ω' h =>
    Finset.sum_congr rfl fun ω'' _ => by
      have : SamePast t.val ω ω'' ↔ SamePast t.val ω' ω'' := ⟨h.symm.trans, h.trans⟩
      simp only [this]
  calc _ = ∑ ω', ∑ ω, (if SamePast t.val ω ω' then y ω / N ω * (Q ω' * tick ω' t) else 0) := by
        refine Finset.sum_congr rfl fun ω' _ => ?_
        have h1 : ∀ ω ∈ (Finset.univ : Finset (Rec R m n)),
            (if SamePast t.val ω ω' then y ω / N ω * (Q ω' * tick ω' t) else 0) =
            (y ω' / N ω' * (Q ω' * tick ω' t)) * if SamePast t.val ω' ω then (1 : ℝ) else 0 :=
          fun ω _ => by
            by_cases h : SamePast t.val ω ω'
            · rw [ite_eq_left h, ite_eq_left h.symm, hy _ _ h, hNs _ _ h, mul_one]
            · rw [ite_eq_right h, ite_eq_right fun h' => h h'.symm, mul_zero]
        rw [Finset.sum_congr rfl h1, ← Finset.mul_sum]
        have := (hN0 ω').ne'
        change _ = y ω' / N ω' * (Q ω' * tick ω' t) * N ω'
        field_simp
    _ = ∑ ω, y ω / N ω * ∑ ω', (if SamePast t.val ω ω' then Q ω' * tick ω' t else 0) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ω _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun ω' _ => by rw [mul_ite, mul_zero]
    _ = 0 := Finset.sum_eq_zero fun ω _ => by rw [hQ.2.2 t ω, mul_zero]

/-- Every trading payoff is a randomized decision of the same level. -/
theorem trade_sub_rand (R : Finset ℝ) (m n : ℕ) (α : ℝ) :
    tradePayoffs R m n α ⊆ randPayoffs R m n α := by
  rintro f ⟨y, hy, rfl⟩
  refine ⟨fun ω => ?_, fun Q hQ => ?_⟩
  · unfold tradePayoff; split_ifs <;> norm_num
  · have h1 : ∀ ω, Q ω * tradePayoff α y ω ≤ Q ω * capital α y n ω := fun ω => by
      refine mul_le_mul_of_nonneg_left ?_ (hQ.1 ω)
      unfold tradePayoff
      split_ifs with h
      · exact h
      · exact hy.2 n le_rfl ω
    refine (Finset.sum_le_sum fun ω _ => h1 ω).trans (le_of_eq ?_)
    simp only [capital, Fin.is_lt, ite_true, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    rw [← Finset.sum_mul, hQ.2.1, one_mul, Finset.sum_comm]
    have : ∀ t ∈ (Finset.univ : Finset (Fin n)), ∑ ω, Q ω * (y t ω * tick ω t) = 0 := fun t _ =>
      null_gain hQ t fun ω ω' h => hy.1 t ω ω' h
    rw [Finset.sum_eq_zero this, add_zero]

/-- A nonnegative density under which every tick has conditional mean zero gives a null law. -/
theorem isNull_of_density (h : IsLaw ν) {N : Rec R m n → ℝ} (h0 : ∀ ω, 0 ≤ N ω)
    (h1 : E0 ν N = 1) (h2 : ∀ (t : Fin n) (g : Rec R m n → ℝ), PastDep t.val g →
      E0 ν (fun ω => g ω * N ω * tick ω t) = 0) : IsNull fun ω => p0 ν ω * N ω := by
  refine ⟨fun ω => mul_nonneg (p0_nonneg h ω) (h0 ω), h1, fun t ω => ?_⟩
  refine Eq.trans ?_ (h2 t (fun ω' => if SamePast t.val ω ω' then 1 else 0) fun a b hab => by
    have : SamePast t.val ω a ↔ SamePast t.val ω b :=
      ⟨fun h => h.trans hab, fun h => h.trans hab.symm⟩
    simp only [this])
  refine Finset.sum_congr rfl fun ω' _ => ?_
  by_cases hs : SamePast t.val ω ω'
  · simp only [hs, ite_true]; ring
  · simp only [hs, ite_false]; ring

end MartingalePowerUnknownTickSizesSynthesis
