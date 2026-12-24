/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module


public import MartingalePowerUnknownTickSizesSynthesis.WeakLimit
public import MartingalePowerUnknownTickSizesSynthesis.Weights

/-!
# Convergence of means of path functionals

An admissible functional depends continuously on a parameter and on finitely many path values at
times in `[0, 1]`, with exponential growth, uniformly over a set of parameters. Let that set be
compact, let the grid satisfy `Grid.OK` and let the scores satisfy `Scores` with a bound `κ ≥ 0`.
Then the mean of the functional over the discrete paths converges to its Brownian mean, uniformly
over the parameters.
-/

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace MartingalePowerUnknownTickSizesSynthesis

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators Classical NNReal ENNReal BoundedContinuousFunction

variable {R : Finset ℝ} {D : ℕ}

/-- A path of the doubled family. -/
abbrev Path (D : ℕ) : Type := Fin D ⊕ Fin D → ℝ≥0 → ℝ

/-- Admissible functionals: continuous in the parameter and in finitely many path values at times in
`[0, 1]`, with exponential growth uniformly over parameters in `K`. -/
def Test (K : Set ℝ) (Φ : ℝ → Path D → ℝ) : Prop :=
  ∃ (s : Finset ((Fin D ⊕ Fin D) × ℝ≥0)) (Ψ : ℝ × (s → ℝ) → ℝ), Continuous Ψ ∧
    (∀ p ∈ s, p.2 ≤ 1) ∧ (∀ u w, Φ u w = Ψ (u, vals s w)) ∧
    ∃ C M : ℝ, 0 ≤ C ∧ 0 ≤ M ∧ ∀ u ∈ K, ∀ x, |Ψ (u, x)| ≤ C * Real.exp (M * ∑ p, |x p|)

variable {K : Set ℝ}

theorem vals_restrict {s t : Finset ((Fin D ⊕ Fin D) × ℝ≥0)} (hst : s ⊆ t) (w : Path D) :
    vals s w = fun p : s => vals t w ⟨p.1, hst p.2⟩ := rfl

theorem sum_restrict_le {s t : Finset ((Fin D ⊕ Fin D) × ℝ≥0)} (hst : s ⊆ t) (x : t → ℝ) :
    ∑ p : s, |x ⟨p.1, hst p.2⟩| ≤ ∑ p, |x p| := by
  have h1 : ∑ p : s, |x ⟨p.1, hst p.2⟩| =
      ∑ q ∈ Finset.univ.map ⟨fun p : s => (⟨p.1, hst p.2⟩ : t), fun p q h => by
        have := congrArg Subtype.val h
        exact Subtype.ext this⟩, |x q| := by rw [Finset.sum_map]; rfl
  rw [h1]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => abs_nonneg _

/-- Composition with a continuous function of two variables of product growth. -/
theorem Test.map₂ {Φ₁ Φ₂ : ℝ → Path D → ℝ} (h₁ : Test K Φ₁) (h₂ : Test K Φ₂) {g : ℝ → ℝ → ℝ}
    (hg : Continuous fun p : ℝ × ℝ => g p.1 p.2) {L : ℝ} (hL : 0 ≤ L)
    (hb : ∀ x y, |g x y| ≤ L * ((1 + |x|) * (1 + |y|))) : Test K fun u w => g (Φ₁ u w) (Φ₂ u w) := by
  classical
  obtain ⟨s, Ψ₁, c1, t1, e1, C₁, M₁, hC₁, hM₁, b1⟩ := h₁
  obtain ⟨t, Ψ₂, c2, t2, e2, C₂, M₂, hC₂, hM₂, b2⟩ := h₂
  have hs : s ⊆ s ∪ t := Finset.subset_union_left
  have ht : t ⊆ s ∪ t := Finset.subset_union_right
  refine ⟨s ∪ t, fun p => g (Ψ₁ (p.1, fun q => p.2 ⟨q.1, hs q.2⟩)) (Ψ₂ (p.1, fun q => p.2 ⟨q.1, ht q.2⟩)),
    ?_, fun p hp => (Finset.mem_union.1 hp).elim (t1 p) (t2 p), fun u w => ?_,
    L * ((1 + C₁) * (1 + C₂)), M₁ + M₂, by positivity, by positivity, fun u hu x => ?_⟩
  · refine hg.comp ((c1.comp ?_).prodMk (c2.comp ?_)) <;> fun_prop
  · simp only [e1, e2]
    rfl
  · refine (hb _ _).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hL
    have h1 := b1 u hu fun q => x ⟨q.1, hs q.2⟩
    have h2 := b2 u hu fun q => x ⟨q.1, ht q.2⟩
    have h3 := mul_le_mul_of_nonneg_left (sum_restrict_le hs x) hM₁
    have h4 := mul_le_mul_of_nonneg_left (sum_restrict_le ht x) hM₂
    set S := ∑ p, |x p|
    have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have k1 : 1 + |Ψ₁ (u, fun q => x ⟨q.1, hs q.2⟩)| ≤ (1 + C₁) * Real.exp (M₁ * S) := by
      have := mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 h3) hC₁
      have := Real.one_le_exp (mul_nonneg hM₁ hS)
      linarith
    have k2 : 1 + |Ψ₂ (u, fun q => x ⟨q.1, ht q.2⟩)| ≤ (1 + C₂) * Real.exp (M₂ * S) := by
      have := mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 h4) hC₂
      have := Real.one_le_exp (mul_nonneg hM₂ hS)
      linarith
    calc _ ≤ ((1 + C₁) * Real.exp (M₁ * S)) * ((1 + C₂) * Real.exp (M₂ * S)) :=
          mul_le_mul k1 k2 (by positivity) (by positivity)
      _ = _ := by
          have : Real.exp ((M₁ + M₂) * S) = Real.exp (M₁ * S) * Real.exp (M₂ * S) := by
            rw [← Real.exp_add]; ring_nf
          rw [this]; ring

theorem Test.const (c : ℝ) : Test K fun _ (_ : Path D) => c :=
  ⟨∅, fun _ => c, continuous_const, by simp, fun _ _ => rfl, |c|, 0, abs_nonneg _, le_rfl,
    fun u _ x => by simp⟩

theorem Test.coord (x : Fin D ⊕ Fin D) {t : ℝ≥0} (ht : t ≤ 1) : Test K fun _ (w : Path D) => w x t :=
  ⟨{(x, t)}, fun p => p.2 ⟨(x, t), Finset.mem_singleton_self _⟩, by fun_prop, by simpa using ht,
    fun _ _ => rfl, 1, 1, zero_le_one, zero_le_one, fun u _ y => by
      have h1 := Finset.single_le_sum (f := fun p => |y p|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ ⟨(x, t), Finset.mem_singleton_self _⟩)
      have h2 := Real.add_one_le_exp (1 * ∑ p, |y p|)
      linarith⟩

theorem Test.add {Φ₁ Φ₂ : ℝ → Path D → ℝ} (h₁ : Test K Φ₁) (h₂ : Test K Φ₂) :
    Test K fun u w => Φ₁ u w + Φ₂ u w :=
  h₁.map₂ h₂ (g := fun x y => x + y) (by fun_prop) zero_le_one fun x y => by
    have := abs_add_le x y
    nlinarith [abs_nonneg x, abs_nonneg y, mul_nonneg (abs_nonneg x) (abs_nonneg y)]

theorem Test.mul {Φ₁ Φ₂ : ℝ → Path D → ℝ} (h₁ : Test K Φ₁) (h₂ : Test K Φ₂) :
    Test K fun u w => Φ₁ u w * Φ₂ u w :=
  h₁.map₂ h₂ (g := fun x y => x * y) (by fun_prop) zero_le_one fun x y => by
    rw [abs_mul]
    nlinarith [abs_nonneg x, abs_nonneg y, mul_nonneg (abs_nonneg x) (abs_nonneg y)]

/-- Composition with a continuous function of linear growth. -/
theorem Test.map {Φ : ℝ → Path D → ℝ} (h : Test K Φ) {g : ℝ → ℝ} (hg : Continuous g) {L : ℝ}
    (hL : 0 ≤ L) (hb : ∀ x, |g x| ≤ L * (1 + |x|)) : Test K fun u w => g (Φ u w) :=
  h.map₂ (Test.const 0) (g := fun x _ => g x) (by fun_prop) hL fun x y => (hb x).trans
    (mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by positivity) (by linarith [abs_nonneg y])) hL)

theorem Test.const_mul {Φ : ℝ → Path D → ℝ} (h : Test K Φ) (c : ℝ) : Test K fun u w => c * Φ u w :=
  (Test.const c).mul h

theorem Test.sub {Φ₁ Φ₂ : ℝ → Path D → ℝ} (h₁ : Test K Φ₁) (h₂ : Test K Φ₂) :
    Test K fun u w => Φ₁ u w - Φ₂ u w := by
  have := h₁.add (h₂.const_mul (-1))
  refine (funext₂ fun u w => ?_ : (fun u w => Φ₁ u w - Φ₂ u w) = _) ▸ this
  ring

theorem Test.congr {Φ Φ' : ℝ → Path D → ℝ} (h : Test K Φ) (e : ∀ u w, Φ' u w = Φ u w) : Test K Φ' :=
  (funext₂ e : Φ' = Φ) ▸ h

theorem Test.list_sum {κ : Type*} (l : List κ) (Φ : κ → ℝ → Path D → ℝ)
    (h : ∀ k ∈ l, Test K (Φ k)) : Test K fun u w => (l.map fun k => Φ k u w).sum := by
  induction l with
  | nil => exact (Test.const 0).congr fun _ _ => by simp
  | cons k l ih =>
    exact ((h k (List.mem_cons_self)).add (ih fun j hj => h j (List.mem_cons_of_mem _ hj))).congr
      fun _ _ => by simp

/-- The evidence at time one computed from a path. -/
def evP (ρ : ℝ) (w : Path D) : Fin D → ℝ :=
  fun j => ρ * w (Sum.inl j) 1 + √(1 - ρ ^ 2) * w (Sum.inr j) 1

/-- Continuous weights of exponential growth evaluated at the evidence are admissible. -/
theorem Test.weight (ρ : ℝ) {ℓ : ℝ → (Fin D → ℝ) → ℝ} (hc : Continuous fun p : ℝ × (Fin D → ℝ) => ℓ p.1 p.2)
    {C M : ℝ} (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hb : ∀ u ∈ K, ∀ z, |ℓ u z| ≤ C * Real.exp (M * ∑ j, |z j|)) :
    Test K fun u w => ℓ u (evP ρ w) := by
  classical
  set s : Finset ((Fin D ⊕ Fin D) × ℝ≥0) := Finset.univ.image fun x => (x, 1) with hs
  have hm : ∀ x : Fin D ⊕ Fin D, (x, (1 : ℝ≥0)) ∈ s := fun x =>
    Finset.mem_image.2 ⟨x, Finset.mem_univ _, rfl⟩
  refine ⟨s, fun p => ℓ p.1 fun j => ρ * p.2 ⟨_, hm (Sum.inl j)⟩ +
    √(1 - ρ ^ 2) * p.2 ⟨_, hm (Sum.inr j)⟩, hc.comp (continuous_fst.prodMk (continuous_pi fun j => by fun_prop)),
    fun p hp => ?_, fun u w => rfl,
    C, M * ((|ρ| + √(1 - ρ ^ 2)) * D), hC, by positivity, fun u hu x => ?_⟩
  · obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hp
    exact le_rfl
  · refine (hb u hu _).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC)
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hM
    have h1 : ∀ q : s, |x q| ≤ ∑ p, |x p| := fun q =>
      Finset.single_le_sum (f := fun p => |x p|) (fun _ _ => abs_nonneg _) (Finset.mem_univ q)
    have h2 : ∀ j ∈ (Finset.univ : Finset (Fin D)), |ρ * x ⟨_, hm (Sum.inl j)⟩ +
        √(1 - ρ ^ 2) * x ⟨_, hm (Sum.inr j)⟩| ≤ (|ρ| + √(1 - ρ ^ 2)) * ∑ p, |x p| := fun j _ => by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), add_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left (h1 _) (abs_nonneg _))
        (mul_le_mul_of_nonneg_left (h1 _) (Real.sqrt_nonneg _))
    have h3 := Finset.sum_le_card_nsmul _ _ _ h2
    rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h3
    exact h3.trans (le_of_eq (by ring))

theorem exp_abs_sum_le {s : Type*} [Fintype s] (M : ℝ) (x : s → ℝ) (hM : 0 ≤ M) :
    Real.exp (M * ∑ p, |x p|) ≤ ∑ ε : s → Bool, Real.exp (∑ p, M * sgn (ε p) * x p) := by
  classical
  refine le_trans (le_of_eq ?_) (Finset.single_le_sum (f := fun ε : s → Bool =>
    Real.exp (∑ p, M * sgn (ε p) * x p)) (fun _ _ => (Real.exp_pos _).le)
    (Finset.mem_univ fun p => decide (0 ≤ x p)))
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases hp : 0 ≤ x p
  · simp [sgn, hp, abs_of_nonneg]
  · simp [sgn, hp, abs_of_neg (not_le.1 hp)]

variable {G : Grid D} {νs : ℕ → {r // r ∈ R} → ℝ} {b a : ℕ → Tk R → ℝ} {κ : ℝ}
  {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {W : Fin D ⊕ Fin D → ℝ≥0 → Ω → ℝ}

theorem memLp_exp_vals (h : IsBrownianFamily W P) (s : Finset ((Fin D ⊕ Fin D) × ℝ≥0)) {M : ℝ}
    (hM : 0 ≤ M) {p : ℝ≥0∞} (hp : p ≠ ∞) :
    MemLp (fun ω => Real.exp (M * ∑ q, |vals s (fun x r => W x r ω) q|)) p P := by
  have h1 : MemLp (fun ω => ∑ ε : s → Bool,
      Real.exp (lin W (cmb s fun q => M * sgn (ε q)) ω)) p P :=
    memLp_finsetSum _ fun ε _ => h.memLp_exp _ hp
  have mv := measurable_vals h s
  refine h1.mono (Measurable.aestronglyMeasurable ?_) (Eventually.of_forall fun ω => ?_)
  · exact Real.measurable_exp.comp ((Finset.measurable_fun_sum _ fun q _ =>
      continuous_abs.measurable.comp ((measurable_pi_apply q).comp mv)).const_mul M)
  · rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
      abs_of_nonneg (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)]
    refine (exp_abs_sum_le M _ hM).trans (le_of_eq ?_)
    exact Finset.sum_congr (Finset.ext fun _ => by simp) fun ε _ => by rw [lin_cmb]

/-- Admissible functionals of Brownian paths have all moments. -/
theorem Test.memLp (h : IsBrownianFamily W P) {Φ : ℝ → Path D → ℝ} (hΦ : Test K Φ) {u : ℝ}
    (hu : u ∈ K) {p : ℝ≥0∞} (hp : p ≠ ∞) : MemLp (fun ω => Φ u fun x r => W x r ω) p P := by
  obtain ⟨s, Ψ, c1, t1, e1, C, M, hC, hM, b1⟩ := hΦ
  simp only [e1]
  have mv := measurable_vals h s
  refine ((memLp_exp_vals h s hM hp).const_mul C).mono
    ((c1.measurable.comp (measurable_const.prodMk mv)).aestronglyMeasurable)
    (Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs, Real.norm_eq_abs]
  exact (b1 u hu _).trans (le_abs_self _)

theorem exists_exp_bound (hG : G.OK R) (hκ : 0 ≤ κ) (hs : Scores νs b a κ)
    (h : IsBrownianFamily W P) {s : Finset ((Fin D ⊕ Fin D) × ℝ≥0)} (hs1 : ∀ p ∈ s, p.2 ≤ 1) {M : ℝ}
    (hM : 0 ≤ M) : ∃ B : ℝ, 0 ≤ B ∧
      ∫ ω, Real.exp (M * ∑ q, |vals s (fun x r => W x r ω) q|) ∂P ≤ B ∧
      ∀ᶠ i in atTop, E0 (νs i)
        (fun ω => Real.exp (M * ∑ q, |vals s (fun x r => pth G b a i x r ω) q|)) ≤ B := by
  set B₂ := ∑ ε : s → Bool, Real.exp ((tot (cmb s fun q => M * sgn (ε q)) * κ) ^ 2 * G.C) with hB₂
  set B₁ := ∫ ω, Real.exp (M * ∑ q, |vals s (fun x r => W x r ω) q|) ∂P with hB₁
  have h1 : 0 ≤ B₁ := integral_nonneg fun _ => (Real.exp_pos _).le
  have h2 : 0 ≤ B₂ := Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le
  refine ⟨B₁ + B₂, by positivity, by linarith, ?_⟩
  have h3 := eventually_all.2 fun ε : s → Bool =>
    exp_bdd hG hκ hs (cmb s fun q => M * sgn (ε q)) (cmb_le hs1 _)
  filter_upwards [h3] with i hi
  have h4 : E0 (νs i) (fun ω => Real.exp (M * ∑ q, |vals s (fun x r => pth G b a i x r ω) q|)) ≤
      ∑ ε : s → Bool, E0 (νs i) fun ω =>
        Real.exp (lin (pth G b a i) (cmb s fun q => M * sgn (ε q)) ω) := by
    rw [← E0_sum]
    refine E0_mono (hs.law i) fun ω => (exp_abs_sum_le M _ hM).trans (le_of_eq ?_)
    exact Finset.sum_congr (Finset.ext fun _ => by simp) fun ε _ => by rw [lin_cmb]
  have h5 := Finset.sum_le_sum fun ε (_ : ε ∈ (Finset.univ : Finset (s → Bool))) => hi ε
  linarith

/-- A continuous cutoff. -/
def ctf (L x : ℝ) : ℝ := max 0 (min 1 (L + 1 - x))

theorem ctf_mem (L x : ℝ) : 0 ≤ ctf L x ∧ ctf L x ≤ 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

/-- Means of admissible functionals converge, uniformly over parameters in a compact set. -/
theorem limit_unif (hG : G.OK R) (hκ : 0 ≤ κ) (hs : Scores νs b a κ) (h : IsBrownianFamily W P)
    (hK : IsCompact K) {Φ : ℝ → Path D → ℝ} (hΦ : Test K Φ) : ∀ ε > 0, ∀ᶠ i in atTop, ∀ u ∈ K,
      |E0 (νs i) (fun ω => Φ u fun x r => pth G b a i x r ω) -
        ∫ ω, Φ u (fun x r => W x r ω) ∂P| < ε := by
  intro ε hε
  have hP : IsProbabilityMeasure P := h.independent.isProbabilityMeasure
  have hint := fun u (hu : u ∈ K) => (hΦ.memLp h hu (p := 1) ENNReal.one_ne_top).integrable le_rfl
  obtain ⟨s, Ψ, c1, t1, e1, C, M, hC, hM, b1⟩ := hΦ
  simp only [e1] at hint ⊢
  obtain ⟨B, hB0, hB1, hB2⟩ := exists_exp_bound hG hκ hs h t1 (M := M + 1) (by linarith)
  obtain ⟨L, hL⟩ : ∃ L : ℝ, 0 ≤ L ∧ C * Real.exp (-L) * B ≤ ε / 8 := by
    have h1 : Tendsto (fun L : ℝ => C * Real.exp (-L) * B) atTop (𝓝 0) := by
      have := ((Real.tendsto_exp_neg_atTop_nhds_zero).const_mul C).mul_const B
      simpa using this
    obtain ⟨L, h2, h3⟩ := ((h1.eventually_le_const (show 0 < ε / 8 by positivity)).and
      (eventually_ge_atTop 0)).exists
    exact ⟨L, h3, h2⟩
  set N : (s → ℝ) → ℝ := fun x => ∑ p, |x p| with hN
  have hNc : Continuous N := by fun_prop
  have hctf : Continuous fun x : s → ℝ => ctf L (N x) := by unfold ctf; fun_prop
  -- the cut functional
  set g : ℝ → (s → ℝ) → ℝ := fun u x => Ψ (u, x) * ctf L (N x) with hg
  have hgc : ∀ u, Continuous (g u) := fun u =>
    (c1.comp (Continuous.prodMk_right u)).mul hctf
  have hzero : ∀ x, L + 1 ≤ N x → ctf L (N x) = 0 := fun x hx => by
    unfold ctf; exact max_eq_left ((min_le_right _ _).trans (by linarith))
  have hgb : ∀ u ∈ K, ∀ x, |g u x| ≤ C * Real.exp (M * (L + 1)) := fun u hu x => by
    have h2 := ctf_mem L (N x)
    rcases le_total (L + 1) (N x) with hx | hx
    · simp only [hg, hzero x hx, mul_zero, abs_zero]; positivity
    · simp only [hg]
      rw [abs_mul, abs_of_nonneg h2.1]
      refine (mul_le_of_le_one_right (abs_nonneg _) h2.2).trans ((b1 u hu x).trans ?_)
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hx hM)) hC
  have htail : ∀ u ∈ K, ∀ x, |Ψ (u, x) - g u x| ≤
      C * Real.exp (-L) * Real.exp ((M + 1) * ∑ p, |x p|) := fun u hu x => by
    have h2 := ctf_mem L (N x)
    have e2 : Ψ (u, x) - g u x = Ψ (u, x) * (1 - ctf L (N x)) := by simp only [hg]; ring
    have h5 : 0 ≤ 1 - ctf L (N x) := by linarith [h2.2]
    have h6 : 1 - ctf L (N x) ≤ 1 := by linarith [h2.1]
    rw [e2, abs_mul, abs_of_nonneg h5]
    rcases le_total L (N x) with hx | hx
    · refine (mul_le_of_le_one_right (abs_nonneg _) h6).trans ((b1 u hu x).trans ?_)
      rw [mul_assoc, ← Real.exp_add]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC
      change M * N x ≤ -L + (M + 1) * N x
      linarith
    · have : ctf L (N x) = 1 := by
        have h3 : 1 ≤ L + 1 - N x := by linarith
        unfold ctf; rw [min_eq_left h3]; norm_num
      have h4 : |Ψ (u, x)| * (1 - ctf L (N x)) = 0 := by rw [this]; ring
      rw [h4]; positivity
  -- a finite net of parameters
  have hT : IsCompact {x : s → ℝ | N x ≤ L + 1} := by
    refine (isCompact_univ_pi fun _ : s => isCompact_Icc (a := -(L + 1)) (b := L + 1)).of_isClosed_subset
      (isClosed_le hNc continuous_const) fun x hx p _ => ?_
    have h2 := Finset.single_le_sum (f := fun p => |x p|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ p)
    exact abs_le.1 (h2.trans hx)
  obtain ⟨η, hη, huc⟩ := Metric.uniformContinuousOn_iff.1
    ((hK.prod hT).uniformContinuousOn_of_continuous c1.continuousOn) (ε / 8) (by positivity)
  obtain ⟨t, htK, htf, hcov⟩ := finite_cover_balls_of_compact hK hη
  have hnet : ∀ u ∈ K, ∀ v ∈ K, dist u v < η → ∀ x, |g u x - g v x| ≤ ε / 8 :=
    fun u hu v hv huv x => by
      have h2 := ctf_mem L (N x)
      have e2 : g u x - g v x = (Ψ (u, x) - Ψ (v, x)) * ctf L (N x) := by simp only [hg]; ring
      rcases le_total (N x) (L + 1) with hx | hx
      · have h3 := huc (u, x) ⟨hu, hx⟩ (v, x) ⟨hv, hx⟩ (by
          rw [Prod.dist_eq, dist_self]; exact max_lt huv hη)
        rw [Real.dist_eq] at h3
        rw [e2, abs_mul, abs_of_nonneg h2.1]
        exact (mul_le_of_le_one_right (abs_nonneg _) h2.2).trans h3.le
      · rw [e2, hzero x hx, mul_zero, abs_zero]; positivity
  have hconv : ∀ v ∈ t, ∀ᶠ i in atTop,
      |E0 (νs i) (fun ω => g v (vals s fun x r => pth G b a i x r ω)) -
        ∫ ω, g v (vals s fun x r => W x r ω) ∂P| < ε / 8 := fun v hv => by
    have h2 := weak_lim (b := b) (a := a) hG hκ hs h t1
      (BoundedContinuousFunction.ofNormedAddCommGroup (g v) (hgc v) _ (hgb v (htK hv)))
    have h3 := (Metric.tendsto_nhds.1 h2) (ε / 8) (by positivity)
    simpa [Real.dist_eq] using h3
  have hconv' := (htf.eventually_all (l := atTop) (p := fun v i =>
    |E0 (νs i) (fun ω => g v (vals s fun x r => pth G b a i x r ω)) -
        ∫ ω, g v (vals s fun x r => W x r ω) ∂P| < ε / 8)).2 hconv
  have mv := measurable_vals h s
  have hgi : ∀ u ∈ K, Integrable (fun ω => g u (vals s fun x r => W x r ω)) P := fun u hu =>
    Integrable.of_bound ((hgc u).measurable.comp mv).aestronglyMeasurable _
      (Eventually.of_forall fun ω => hgb u hu _)
  have hei := (memLp_exp_vals h s (M := M + 1) (by linarith) (p := 1) ENNReal.one_ne_top).integrable le_rfl
  filter_upwards [hconv', hB2] with i hi hBi
  intro u hu
  obtain ⟨v, hv, huv⟩ := Set.mem_iUnion₂.1 (hcov hu)
  have huv' : dist u v < η := huv
  have hvK := htK hv
  -- discrete side
  have d1 : |E0 (νs i) (fun ω => Ψ (u, vals s fun x r => pth G b a i x r ω)) -
      E0 (νs i) (fun ω => g u (vals s fun x r => pth G b a i x r ω))| ≤ ε / 8 := by
    rw [← E0_sub]
    refine (E0_abs_le (hs.law i) _).trans ((E0_mono (hs.law i) fun ω => htail u hu _).trans ?_)
    rw [E0_mul_left]
    exact (mul_le_mul_of_nonneg_left hBi (by positivity)).trans hL.2
  have d2 : |E0 (νs i) (fun ω => g u (vals s fun x r => pth G b a i x r ω)) -
      E0 (νs i) (fun ω => g v (vals s fun x r => pth G b a i x r ω))| ≤ ε / 8 := by
    rw [← E0_sub]
    refine (E0_abs_le (hs.law i) _).trans
      ((E0_mono (hs.law i) fun ω => hnet u hu v hvK huv' _).trans ?_)
    rw [E0_const (hs.law i)]
  -- Brownian side
  have d3 : |∫ ω, Ψ (u, vals s fun x r => W x r ω) ∂P -
      ∫ ω, g u (vals s fun x r => W x r ω) ∂P| ≤ ε / 8 := by
    rw [← integral_sub (hint u hu) (hgi u hu)]
    refine (abs_integral_le_integral_abs).trans ((integral_mono ((hint u hu).sub (hgi u hu)).abs
      (hei.const_mul _) fun ω => htail u hu _).trans ?_)
    rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left hB1 (by positivity)).trans hL.2
  have d4 : |∫ ω, g u (vals s fun x r => W x r ω) ∂P -
      ∫ ω, g v (vals s fun x r => W x r ω) ∂P| ≤ ε / 8 := by
    rw [← integral_sub (hgi u hu) (hgi v hvK)]
    refine (abs_integral_le_integral_abs).trans ((integral_mono ((hgi u hu).sub (hgi v hvK)).abs
      (integrable_const _) fun ω => hnet u hu v hvK huv' _).trans ?_)
    simp
  have d5 := hi v hv
  rw [abs_lt]
  have a1 := abs_le.1 d1
  have a2 := abs_le.1 d2
  have a3 := abs_le.1 d3
  have a4 := abs_le.1 d4
  have a5 := abs_lt.1 d5
  constructor <;> linarith

end MartingalePowerUnknownTickSizesSynthesis
