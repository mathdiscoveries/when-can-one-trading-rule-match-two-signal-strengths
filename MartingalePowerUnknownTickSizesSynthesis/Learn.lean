/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module


public import MartingalePowerUnknownTickSizesSynthesis.Power

/-!
# One rule for every magnitude law

The first ticks are not traded. Their magnitudes give an empirical law, and the rule then follows
stakes chosen for that law.
-/

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace MartingalePowerUnknownTickSizesSynthesis

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators Classical NNReal ENNReal

section finite
variable {R : Finset ℝ} {m n : ℕ} {ν : {r // r ∈ R} → ℝ}

/-- `g` depends only on the magnitudes of the first `k₀` ticks. -/
def EarlyMag {β : Type*} (k₀ : ℕ) (g : Rec R m n → β) : Prop := ∀ ω ω' : Rec R m n,
  (∀ t : Fin n, t.val < k₀ → (ω.2 t).1 = (ω'.2 t).1) → g ω = g ω'

/-- Replace the early magnitudes of `ω` by those of `ω'`. -/
def mix (k₀ : ℕ) (ω ω' : Rec R m n) : Rec R m n :=
  (ω.1, fun t => if t.val < k₀ then ((ω'.2 t).1, (ω.2 t).2) else ω.2 t)

theorem E0_split (hν : IsLaw ν) {k₀ : ℕ} {g f : Rec R m n → ℝ} (hg : EarlyMag k₀ g)
    (hf : LateDep k₀ f) : E0 ν (fun ω => g ω * f ω) = E0 ν g * E0 ν f := by
  have hmm : ∀ ω ω' : Rec R m n, mix k₀ (mix k₀ ω ω') (mix k₀ ω' ω) = ω := fun ω ω' => by
    refine Prod.ext rfl (funext fun t => ?_)
    simp only [mix]
    by_cases ht : t.val < k₀
    · simp [ht]
    · simp [ht]
  have hinv : Function.Involutive fun p : Rec R m n × Rec R m n => (mix k₀ p.1 p.2, mix k₀ p.2 p.1) :=
    fun p => Prod.ext (hmm p.1 p.2) (hmm p.2 p.1)
  have hp : ∀ ω ω' : Rec R m n, p0 ν (mix k₀ ω ω') * p0 ν (mix k₀ ω' ω) = p0 ν ω * p0 ν ω' :=
    fun ω ω' => by
      unfold p0
      have e : ∀ c a b : ℝ, (c * a) * (c * b) = c * c * (a * b) := fun c a b => by ring
      rw [e, e, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      congr 1
      refine Finset.prod_congr rfl fun t _ => ?_
      simp only [mix]
      by_cases ht : t.val < k₀
      · simp only [ht, ite_true]; ring
      · simp only [ht, ite_false]
  have h1 : E0 ν g * E0 ν f = ∑ p : Rec R m n × Rec R m n, p0 ν p.1 * p0 ν p.2 * (g p.1 * f p.2) := by
    rw [Fintype.sum_prod_type fun p : Rec R m n × Rec R m n =>
      p0 ν p.1 * p0 ν p.2 * (g p.1 * f p.2)]
    unfold E0
    rw [Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have h2 : E0 ν (fun ω => g ω * f ω) =
      ∑ p : Rec R m n × Rec R m n, p0 ν p.1 * p0 ν p.2 * (g p.2 * f p.2) := by
    have h3 := E0_const (m := m) (n := n) hν 1
    rw [Fintype.sum_prod_type fun p : Rec R m n × Rec R m n =>
      p0 ν p.1 * p0 ν p.2 * (g p.2 * f p.2)]
    unfold E0 at h3 ⊢
    simp only [mul_one] at h3
    simp only [mul_assoc, ← Finset.mul_sum]
    rw [← Finset.sum_mul, h3, one_mul]
  rw [h1, h2, ← Equiv.sum_comp (hinv.toPerm _)]
  refine Finset.sum_congr rfl fun p _ => ?_
  change p0 ν (mix k₀ p.1 p.2) * p0 ν (mix k₀ p.2 p.1) *
    (g (mix k₀ p.2 p.1) * f (mix k₀ p.2 p.1)) = _
  rw [hp]
  have e1 : g (mix k₀ p.2 p.1) = g p.1 := hg _ _ fun t ht => by simp [mix, ht]
  have e2 : f (mix k₀ p.2 p.1) = f p.2 := hf _ _ rfl
    (fun t => by simp only [mix]; split_ifs <;> rfl) fun t ht => by simp [mix, not_lt.2 ht]
  rw [e1, e2]

/-- The empirical law of the first `k₀` magnitudes. -/
def emp (k₀ : ℕ) (ω : Rec R m n) (r : {r // r ∈ R}) : ℝ :=
  (∑ t ∈ Finset.range k₀, atk (fun _ _ e => if e.1 = r then (1 : ℝ) else 0) t ω) / k₀

theorem emp_early (k₀ : ℕ) : EarlyMag (R := R) (m := m) (n := n) k₀ (emp k₀) := fun ω ω' h => by
  funext r
  unfold emp
  congr 1
  refine Finset.sum_congr rfl fun t ht => ?_
  unfold atk
  split_ifs with h1
  · simp only [h ⟨t, h1⟩ (Finset.mem_range.1 ht)]
  · rfl

theorem emp_law {k₀ : ℕ} (h0 : 1 ≤ k₀) (hn : k₀ ≤ n) (ω : Rec R m n) : IsLaw (emp k₀ ω) := by
  have h1 : (0 : ℝ) < k₀ := by exact_mod_cast h0
  constructor
  · intro r
    refine div_nonneg (Finset.sum_nonneg fun t _ => ?_) h1.le
    unfold atk
    split_ifs
    · simp only; split_ifs <;> norm_num
    · exact le_rfl
  · unfold emp
    rw [← Finset.sum_div, Finset.sum_comm, div_eq_one_iff_eq h1.ne']
    calc _ = ∑ t ∈ Finset.range k₀, (1 : ℝ) := Finset.sum_congr rfl fun t ht => by
          have ht' : t < n := (Finset.mem_range.1 ht).trans_le hn
          simp [atk, ht']
      _ = k₀ := by simp

/-- The empirical law is close to the true one. -/
theorem emp_sq (hν : IsLaw ν) {k₀ : ℕ} (h0 : 1 ≤ k₀) (hn : k₀ ≤ n) (r : {r // r ∈ R}) :
    E0 ν (fun ω : Rec R m n => (emp k₀ ω r - ν r) ^ 2) ≤ 1 / k₀ := by
  have h1 : (0 : ℝ) < k₀ := by exact_mod_cast h0
  set X : ℕ → Rec R m n → Tk R → ℝ := fun _ _ e => (if e.1 = r then (1 : ℝ) else 0) - ν r with hX
  have hr1 : ν r ≤ 1 := by
    rw [← hν.2]; exact Finset.single_le_sum (fun r _ => hν.1 r) (Finset.mem_univ _)
  have hm : ∀ j ω, E1 ν (X j ω) = 0 := fun j ω => by
    have : X j ω = fun e => (if e.1 = r then (1 : ℝ) else 0) + -ν r := by
      funext e; simp [hX, sub_eq_add_neg]
    rw [this, E1_add, E1_const hν, E1_sign_free ν fun s => if s = r then (1 : ℝ) else 0]
    simp
  have e : ∀ ω : Rec R m n, emp k₀ ω r - ν r = gains X k₀ ω / k₀ := fun ω => by
    unfold emp gains
    rw [eq_div_iff h1.ne', sub_mul, div_mul_cancel₀ _ h1.ne']
    have : ∀ t ∈ Finset.range k₀, atk X t ω =
        atk (fun _ _ e => if e.1 = r then (1 : ℝ) else 0) t ω - ν r := fun t ht => by
      have ht' : t < n := (Finset.mem_range.1 ht).trans_le hn
      simp only [atk, ht', dite_true, hX]
    rw [Finset.sum_congr rfl this, Finset.sum_sub_distrib]
    simp [mul_comm]
  simp only [e, div_pow, div_eq_mul_inv _ ((k₀ : ℝ) ^ 2)]
  rw [E0_mul_right, E0_gains_sq hν (fun _ _ _ _ _ => rfl) hm hn]
  have h2 : E0 ν (qv ν X k₀ : Rec R m n → ℝ) ≤ k₀ := by
    rw [← E0_const (m := m) (n := n) hν (k₀ : ℝ)]
    refine E0_mono hν fun ω => ?_
    calc qv ν X k₀ ω ≤ ∑ j ∈ Finset.range k₀, (1 : ℝ) := Finset.sum_le_sum fun j _ => by
          unfold cvar
          rw [← E1_const hν 1]
          refine E1_mono hν fun e => ?_
          have := hν.1 r
          simp only [hX]
          split_ifs <;> nlinarith
      _ = k₀ := by simp
  rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) h1]
  nlinarith

/-- The chance that the empirical law is off by more than `δ`. -/
theorem emp_far (hν : IsLaw ν) {k₀ : ℕ} (h0 : 1 ≤ k₀) (hn : k₀ ≤ n) {δ : ℝ} (hδ : 0 < δ) :
    1 - R.card / (k₀ * δ ^ 2) ≤
      E0 ν fun ω : Rec R m n => if ∀ r, |ν r - emp k₀ ω r| ≤ δ then (1 : ℝ) else 0 := by
  have h1 : (0 : ℝ) < k₀ := by exact_mod_cast h0
  have hpt : ∀ ω : Rec R m n, 1 - ∑ r, (emp k₀ ω r - ν r) ^ 2 * (δ ^ 2)⁻¹ ≤
      if ∀ r, |ν r - emp k₀ ω r| ≤ δ then (1 : ℝ) else 0 := fun ω => by
    have p : ∀ r, 0 ≤ (emp k₀ ω r - ν r) ^ 2 * (δ ^ 2)⁻¹ := fun r => by positivity
    split_ifs with hc
    · have := Finset.sum_nonneg fun r (_ : r ∈ Finset.univ) => p r
      linarith
    · push Not at hc
      obtain ⟨r, hr⟩ := hc
      have a1 : 1 ≤ (emp k₀ ω r - ν r) ^ 2 * (δ ^ 2)⁻¹ := by
        rw [← div_eq_mul_inv, one_le_div (by positivity), ← sq_abs (emp k₀ ω r - ν r), abs_sub_comm]
        exact pow_le_pow_left₀ hδ.le hr.le 2
      have := Finset.single_le_sum (fun r _ => p r) (Finset.mem_univ r)
      linarith
  refine le_trans ?_ (E0_mono hν hpt)
  rw [E0_sub, E0_const hν, E0_sum]
  have : ∑ r, E0 ν (fun ω : Rec R m n => (emp k₀ ω r - ν r) ^ 2 * (δ ^ 2)⁻¹) ≤
      R.card / (k₀ * δ ^ 2) := by
    calc _ ≤ ∑ _r : {r // r ∈ R}, 1 / (k₀ : ℝ) * (δ ^ 2)⁻¹ := Finset.sum_le_sum fun r _ => by
          rw [E0_mul_right]
          exact mul_le_mul_of_nonneg_right (emp_sq hν h0 hn r) (by positivity)
      _ = _ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]; field_simp
  linarith

/-- Follow the stakes chosen for the empirical law. -/
def follow (k₀ : ℕ) (Yo : ({r // r ∈ R} → ℝ) → Fin n → Rec R m n → ℝ) (t : Fin n) (ω : Rec R m n) :
    ℝ := if t.val < k₀ then 0 else Yo (emp k₀ ω) t ω

theorem follow_capital {α : ℝ} {k₀ : ℕ} {Yo : ({r // r ∈ R} → ℝ) → Fin n → Rec R m n → ℝ}
    (hY : ∀ e, Good α k₀ (Yo e)) (k : ℕ) (ω : Rec R m n) :
    capital α (follow k₀ Yo) k ω = capital α (Yo (emp k₀ ω)) k ω := by
  unfold capital
  congr 1
  refine Finset.sum_congr rfl fun t _ => ?_
  have : follow k₀ Yo t ω = Yo (emp k₀ ω) t ω := by
    unfold follow
    split_ifs with ht
    · exact ((hY _).zero t ω ht).symm
    · rfl
  rw [this]

theorem follow_adm {α : ℝ} {k₀ : ℕ} {Yo : ({r // r ∈ R} → ℝ) → Fin n → Rec R m n → ℝ}
    (hY : ∀ e, Good α k₀ (Yo e)) : Adm α (follow k₀ Yo) := by
  constructor
  · intro t ω ω' h
    unfold follow
    split_ifs with ht
    · rfl
    · have h1 : emp k₀ ω = emp k₀ ω' := emp_early k₀ ω ω' fun s hs => by
        rw [h.2 s (by omega)]
      rw [h1]
      exact (hY _).adm.1 t ω ω' h
  · intro k hk ω
    rw [follow_capital hY]
    exact (hY _).adm.2 k hk ω

/-- The combined rule is nearly as good as its parts. -/
theorem follow_lower (hν : IsLaw ν) {α : ℝ} {k₀ : ℕ} (h0 : 1 ≤ k₀) (hn : k₀ ≤ n)
    {Yo : ({r // r ∈ R} → ℝ) → Fin n → Rec R m n → ℝ} (hY : ∀ e, Good α k₀ (Yo e))
    {W : (ℕ → Bool) → ℝ} (hW : ∀ ω : Rec R m n, 0 ≤ W (sig ω)) {c δ : ℝ} (hc : c ≤ 1) (hδ : 0 < δ)
    (h : ∀ e, IsLaw e → (∀ r, |ν r - e r| ≤ δ) →
      c ≤ E0 ν fun ω : Rec R m n => W (sig ω) * tradePayoff α (Yo e) ω) :
    c - R.card / (k₀ * δ ^ 2) ≤
      E0 ν fun ω : Rec R m n => W (sig ω) * tradePayoff α (follow k₀ Yo) ω := by
  set T := E0 ν fun ω : Rec R m n => W (sig ω) * tradePayoff α (follow k₀ Yo) ω with hT
  have hT0 : 0 ≤ T := E0_nonneg hν fun ω => mul_nonneg (hW _) (trade_unit _ _ ω).1
  have hb0 : (0 : ℝ) ≤ R.card / (k₀ * δ ^ 2) := by positivity
  rcases le_or_gt c 0 with hc0 | hc0
  · linarith
  set 𝓔 : Finset ({r // r ∈ R} → ℝ) := Finset.univ.image (emp (m := m) (n := n) k₀) with h𝓔
  have mem : ∀ ω : Rec R m n, emp k₀ ω ∈ 𝓔 := fun ω =>
    Finset.mem_image_of_mem _ (Finset.mem_univ ω)
  have e1 : T = ∑ e ∈ 𝓔, E0 ν (fun ω : Rec R m n => if emp k₀ ω = e then (1 : ℝ) else 0) *
      E0 ν fun ω : Rec R m n => W (sig ω) * tradePayoff α (Yo e) ω := by
    have h1 : ∀ ω : Rec R m n, W (sig ω) * tradePayoff α (follow k₀ Yo) ω =
        ∑ e ∈ 𝓔, (if emp k₀ ω = e then (1 : ℝ) else 0) *
          (W (sig ω) * tradePayoff α (Yo e) ω) := fun ω => by
      simp only [ite_mul, one_mul, zero_mul]
      rw [Finset.sum_ite_eq, ite_eq_left (mem ω)]
      unfold tradePayoff
      rw [follow_capital hY]
    rw [hT]
    simp only [h1]
    rw [E0_sum]
    refine Finset.sum_congr rfl fun e _ => E0_split hν (k₀ := k₀) (fun ω ω' h => ?_) fun ω ω' h1 h2 h3 => ?_
    · rw [emp_early k₀ ω ω' h]
    · rw [sig_congr h1 h2, (hY e).late ω ω' h1 h2 h3]
  have e2 : (E0 ν fun ω : Rec R m n => if ∀ r, |ν r - emp k₀ ω r| ≤ δ then (1 : ℝ) else 0) =
      ∑ e ∈ 𝓔, E0 ν (fun ω : Rec R m n => if emp k₀ ω = e then (1 : ℝ) else 0) *
        if ∀ r, |ν r - e r| ≤ δ then (1 : ℝ) else 0 := by
    simp only [← E0_mul_right]
    rw [← E0_sum]
    refine E0_congr fun ω => ?_
    simp only [ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_eq, ite_eq_left (mem ω)]
  have h1 := emp_far (R := R) (m := m) (n := n) hν h0 hn hδ
  have h2 : c * (E0 ν fun ω : Rec R m n => if ∀ r, |ν r - emp k₀ ω r| ≤ δ then (1 : ℝ) else 0) ≤ T := by
    rw [e1, e2, Finset.mul_sum]
    refine Finset.sum_le_sum fun e he => ?_
    obtain ⟨ω, -, rfl⟩ := Finset.mem_image.1 he
    have p1 : 0 ≤ E0 ν (fun ω' : Rec R m n => if emp k₀ ω' = emp k₀ ω then (1 : ℝ) else 0) :=
      E0_nonneg hν fun _ => by split_ifs <;> norm_num
    split_ifs with hd
    · have := mul_le_mul_of_nonneg_left (h _ (emp_law h0 hn ω) hd) p1
      linarith
    · rw [mul_zero, mul_zero]
      exact mul_nonneg p1 (E0_nonneg hν fun ω => mul_nonneg (hW _) (trade_unit _ _ ω).1)
  have h3 : c * (1 - R.card / (k₀ * δ ^ 2)) ≤ T := (mul_le_mul_of_nonneg_left h1 hc0.le).trans h2
  nlinarith

theorem good_zero {α : ℝ} (hα : 0 ≤ α) (k₀ : ℕ) :
    Good (R := R) (m := m) (n := n) α k₀ fun _ _ => 0 :=
  ⟨adm_zero hα, fun _ _ _ _ _ => by simp [tradePayoff, capital], fun _ _ _ => rfl⟩

end finite

/-- The tolerance for the empirical law. -/
def tol (n : ℕ) : ℝ := √(1 / √(kk n : ℝ))

theorem tol_lim : Tendsto tol atTop (𝓝 0) := by
  have h1 : Tendsto (fun n => 1 / √(kk n : ℝ)) atTop (𝓝 0) := inv_sqrt_lim.comp kk_top
  have := h1.sqrt
  rwa [Real.sqrt_zero] at this

/-- **One rule for all laws.** Suppose that for every admitted sequence of sizes, every full-support
law and every `ε > 0` there are good stakes that reach the benchmark up to `ε`, uniformly over
`𝒰 ε`, from some index on along each sequence of laws that converges to that law. Then, under the
conditions on `𝒰`, `W`, `b` and `𝒮` below, a single family of admissible stakes does so for every
fixed full-support law. -/
theorem learn {R : Finset ℝ} {α : ℝ} (hα : 0 ≤ α) {U : Type*} (𝒰 : ℝ → Set U)
    (h𝒰 : ∀ ε ε', 0 < ε' → ε' ≤ ε → 𝒰 ε ⊆ 𝒰 ε') (W : ℕ → ℕ → U → (ℕ → Bool) → ℝ)
    (b : ℕ → ℕ → ({r // r ∈ R} → ℝ) → U → ℝ) (𝒮 : Set ((ℕ → ℕ) × (ℕ → ℕ)))
    (hn : ∀ q ∈ 𝒮, Tendsto q.2 atTop atTop)
    (hW : ∀ q ∈ 𝒮, ∀ ε > 0, ∀ᶠ i in atTop, ∀ u ∈ 𝒰 ε,
      (∀ ω : Rec R (q.1 i) (q.2 i), 0 ≤ W (q.1 i) (q.2 i) u (sig ω)) ∧
      ∀ ν : {r // r ∈ R} → ℝ, IsLaw ν → b (q.1 i) (q.2 i) ν u ≤ 1)
    (H : ∀ q ∈ 𝒮, ∀ ν : {r // r ∈ R} → ℝ, FullLaw ν → ∀ ε > 0,
      ∃ y : (i : ℕ) → Fin (q.2 i) → Rec R (q.1 i) (q.2 i) → ℝ, (∀ i, Good α (kk (q.2 i)) (y i)) ∧
        ∀ νs : ℕ → {r // r ∈ R} → ℝ, (∀ i, IsLaw (νs i)) →
          (∀ r, Tendsto (fun i => νs i r) atTop (𝓝 (ν r))) → ∀ᶠ i in atTop, ∀ u ∈ 𝒰 ε,
            b (q.1 i) (q.2 i) (νs i) u - ε ≤ E0 (νs i) fun ω : Rec R (q.1 i) (q.2 i) =>
              W (q.1 i) (q.2 i) u (sig ω) * tradePayoff α (y i) ω) :
    ∃ Y : (m n : ℕ) → Fin n → Rec R m n → ℝ, (∀ m n, Adm α (Y m n)) ∧
      ∀ q ∈ 𝒮, ∀ ν : {r // r ∈ R} → ℝ, FullLaw ν → ∀ ε > 0, ∀ᶠ i in atTop, ∀ u ∈ 𝒰 ε,
        b (q.1 i) (q.2 i) ν u - ε ≤ E0 ν fun ω : Rec R (q.1 i) (q.2 i) =>
          W (q.1 i) (q.2 i) u (sig ω) * tradePayoff α (Y (q.1 i) (q.2 i)) ω := by
  -- stakes of quality `k` for all laws near `e`
  set lev : (m n : ℕ) → ({r // r ∈ R} → ℝ) → ℕ → (Fin n → Rec R m n → ℝ) → Prop := fun m n e k y =>
    Good α (kk n) y ∧ ∀ ν : {r // r ∈ R} → ℝ, IsLaw ν → (∀ r, |ν r - e r| ≤ tol n) →
      ∀ u ∈ 𝒰 (1 / ((k : ℝ) + 1)), b m n ν u - 1 / ((k : ℝ) + 1) ≤
        E0 ν fun ω : Rec R m n => W m n u (sig ω) * tradePayoff α y ω with hlev
  set K : (m n : ℕ) → ({r // r ∈ R} → ℝ) → ℕ := fun m n e =>
    Nat.findGreatest (fun k => ∃ y, lev m n e k y) n with hK
  set Yo : (m n : ℕ) → ({r // r ∈ R} → ℝ) → Fin n → Rec R m n → ℝ := fun m n e =>
    if h : ∃ y, lev m n e (K m n e) y then h.choose else fun _ _ => 0 with hYo
  have good : ∀ m n e, Good α (kk n) (Yo m n e) := fun m n e => by
    simp only [hYo]
    split_ifs with h
    · exact h.choose_spec.1
    · exact good_zero hα _
  refine ⟨fun m n => follow (kk n) (Yo m n), fun m n => follow_adm (good m n), ?_⟩
  intro q hq ν hν ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (half_pos hε)
  obtain ⟨y, hy, hy2⟩ := H q hq ν hν (1 / ((k : ℝ) + 1)) (by positivity)
  have hnq := hn q hq
  -- the stakes `y` have quality `k` for all laws near a law near `ν`
  have near : ∀ᶠ i in atTop, ∀ ν' : {r // r ∈ R} → ℝ, IsLaw ν' →
      (∀ r, |ν' r - ν r| ≤ 2 * tol (q.2 i)) → ∀ u ∈ 𝒰 (1 / ((k : ℝ) + 1)),
        b (q.1 i) (q.2 i) ν' u - 1 / ((k : ℝ) + 1) ≤ E0 ν' fun ω : Rec R (q.1 i) (q.2 i) =>
          W (q.1 i) (q.2 i) u (sig ω) * tradePayoff α (y i) ω := by
    set Bad : ℕ → ({r // r ∈ R} → ℝ) → Prop := fun i ν' => IsLaw ν' ∧
      (∀ r, |ν' r - ν r| ≤ 2 * tol (q.2 i)) ∧ ¬∀ u ∈ 𝒰 (1 / ((k : ℝ) + 1)),
        b (q.1 i) (q.2 i) ν' u - 1 / ((k : ℝ) + 1) ≤ E0 ν' fun ω : Rec R (q.1 i) (q.2 i) =>
          W (q.1 i) (q.2 i) u (sig ω) * tradePayoff α (y i) ω with hBad
    set νs : ℕ → {r // r ∈ R} → ℝ := fun i => if h : ∃ ν', Bad i ν' then h.choose else ν with hνs
    have t0 : ∀ n, 0 ≤ tol n := fun n => Real.sqrt_nonneg _
    have s1 : ∀ i, IsLaw (νs i) := fun i => by
      simp only [hνs]; split_ifs with h
      exacts [h.choose_spec.1, hν.isLaw]
    have s2 : ∀ i r, |νs i r - ν r| ≤ 2 * tol (q.2 i) := fun i r => by
      simp only [hνs]; split_ifs with h
      · exact h.choose_spec.2.1 r
      · rw [sub_self, abs_zero]; exact mul_nonneg (by norm_num) (t0 _)
    have s3 : ∀ r, Tendsto (fun i => νs i r) atTop (𝓝 (ν r)) := fun r => by
      have h1 : Tendsto (fun i => 2 * tol (q.2 i)) atTop (𝓝 0) := by
        simpa using (tol_lim.comp hnq).const_mul 2
      rw [tendsto_iff_dist_tendsto_zero]
      exact squeeze_zero (fun _ => dist_nonneg) (fun i => by rw [Real.dist_eq]; exact s2 i r) h1
    filter_upwards [hy2 νs s1 s3] with i hi ν' hν' hd
    by_contra hc
    have hex : ∃ ν', Bad i ν' := ⟨ν', hν', hd, hc⟩
    have : νs i = hex.choose := by simp only [hνs]; exact dite_eq_left hex
    rw [this] at hi
    exact hex.choose_spec.2.2 hi
  -- the failure probability
  have fail : Tendsto (fun i => (R.card : ℝ) / (kk (q.2 i) * tol (q.2 i) ^ 2)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun i => (R.card : ℝ) * (1 / √(kk (q.2 i) : ℝ))) atTop (𝓝 0) := by
      simpa using ((inv_sqrt_lim.comp kk_top).comp hnq).const_mul (R.card : ℝ)
    refine h1.congr' ?_
    filter_upwards [(kk_top.comp hnq).eventually_ge_atTop 1] with i hi
    have h2 : (0 : ℝ) < kk (q.2 i) := by exact_mod_cast hi
    have h3 := Real.mul_self_sqrt h2.le
    have h4 := Real.sqrt_pos.2 h2
    rw [tol, Real.sq_sqrt (by positivity)]
    rw [mul_one_div, mul_one_div, div_eq_div_iff h4.ne' (by positivity)]
    field_simp
    linear_combination (-(R.card : ℝ)) * h3
  filter_upwards [near, hW q hq ε hε, hW q hq _ (half_pos hε),
    fail.eventually_le_const (half_pos hε), (kk_top.comp hnq).eventually_ge_atTop 1,
    hnq.eventually_ge_atTop k] with i i1 i2 i2' i3 i4 i5 u hu
  obtain ⟨w0, w1⟩ := i2 u hu
  have hkn : kk (q.2 i) ≤ q.2 i := by have := kk_two (q.2 i); omega
  have htol : 0 < tol (q.2 i) := by
    have : (0 : ℝ) < kk (q.2 i) := by exact_mod_cast i4
    unfold tol; positivity
  have key := follow_lower (R := R) (m := q.1 i) (n := q.2 i) hν.isLaw (α := α) (k₀ := kk (q.2 i))
    i4 hkn (good (q.1 i) (q.2 i)) (W := W (q.1 i) (q.2 i) u) w0
    (c := b (q.1 i) (q.2 i) ν u - ε / 2) (δ := tol (q.2 i))
    (by linarith [w1 ν hν.isLaw]) htol fun e he hd => by
      have hP : ∃ y, lev (q.1 i) (q.2 i) e k y := by
        refine ⟨y i, hy i, fun ν' hν' hd' u hu => i1 ν' hν' (fun r => ?_) u hu⟩
        have a1 := hd' r
        have a2 := hd r
        have a3 := abs_sub_le (ν' r) (e r) (ν r)
        rw [abs_sub_comm (e r) (ν r)] at a3
        linarith
      have hspec : ∃ y, lev (q.1 i) (q.2 i) e (K (q.1 i) (q.2 i) e) y :=
        Nat.findGreatest_spec (P := fun k => ∃ y, lev (q.1 i) (q.2 i) e k y) i5 hP
      have hkK : k ≤ K (q.1 i) (q.2 i) e :=
        Nat.le_findGreatest (P := fun k => ∃ y, lev (q.1 i) (q.2 i) e k y) i5 hP
      have hYe : Yo (q.1 i) (q.2 i) e = hspec.choose := by
        simp only [hYo]; exact dite_eq_left hspec
      have hle : 1 / ((K (q.1 i) (q.2 i) e : ℝ) + 1) ≤ 1 / ((k : ℝ) + 1) := by
        have : (k : ℝ) ≤ K (q.1 i) (q.2 i) e := by exact_mod_cast hkK
        gcongr
      have h1 := hspec.choose_spec.2 ν hν.isLaw hd u (h𝒰 ε _ (by positivity) (by linarith) hu)
      rw [hYe]
      linarith
  linarith

end MartingalePowerUnknownTickSizesSynthesis
