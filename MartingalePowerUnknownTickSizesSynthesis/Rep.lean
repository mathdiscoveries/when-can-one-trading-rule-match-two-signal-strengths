/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import MartingalePowerUnknownTickSizesSynthesis.GaussMoments
public import MartingalePowerUnknownTickSizesSynthesis.TrigTotal
public import MartingalePowerUnknownTickSizesSynthesis.BrownianExistence

/-!
# Brownian martingale representation

A square-integrable function of the paths up to time one that has mean zero and is orthogonal to
every elementary integral with a trigonometric coefficient is zero. The proof telescopes the
martingale `exp(s_k) cos(φ + Θ_k)` along a fine time grid. Each step is an elementary integral plus
a remainder, the remainders are pairwise orthogonal, and their mean squares add to at most a
constant over the number of steps.
-/

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace MartingalePowerUnknownTickSizesSynthesis

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {ι : Type*} {W : ι → ℝ≥0 → Ω → ℝ}

/-- `X` is orthogonal to the elementary integrals over `[0, 1]` against coordinate `i` whose
coefficient is the cosine of a combination of past values. -/
def TrigOrth (P : Measure Ω) (W : ι → ℝ≥0 → Ω → ℝ) (i : ι) (X : Ω → ℝ) : Prop :=
  ∀ (c : Comb ι) (φ : ℝ) (a b : ℝ≥0), a ≤ b → b ≤ 1 → (∀ x ∈ c, x.2.2 ≤ a) →
    ∫ ω, X ω * (Real.cos (φ + lin W c ω) * (W i b ω - W i a ω)) ∂P = 0

/-- One step of the exponential martingale: the real function behind the remainder. -/
def stepA (v x : ℝ) : ℝ := Real.exp (v / 2) * Real.cos x - 1
def stepB (v x : ℝ) : ℝ := x - Real.exp (v / 2) * Real.sin x

theorem step_bound {v : ℝ} (h0 : 0 ≤ v) (h1 : v ≤ 1) (θ x : ℝ) :
    |Real.cos θ * stepA v x + Real.sin θ * stepB v x| ≤ v + x ^ 2 := by
  have e : Real.cos θ * stepA v x + Real.sin θ * stepB v x =
      (Real.exp (v / 2) - 1) * Real.cos (θ + x) +
        (Real.cos θ * (Real.cos x - 1) + Real.sin θ * (x - Real.sin x)) := by
    rw [Real.cos_add, stepA, stepB]; ring
  have h2 : |Real.exp (v / 2) - 1| ≤ v := by
    have := Real.abs_exp_sub_one_le (x := v / 2) (by rw [abs_of_nonneg (by linarith)]; linarith)
    rw [abs_of_nonneg (show (0 : ℝ) ≤ v / 2 by linarith)] at this; linarith
  have h3 : |Real.cos x - 1| ≤ x ^ 2 / 2 := by
    rw [abs_le]; constructor
    · linarith [Real.one_sub_sq_div_two_le_cos (x := x)]
    · linarith [Real.cos_le_one x, sq_nonneg x]
  have h4 : |x - Real.sin x| ≤ x ^ 2 / 2 := by
    rcases le_or_gt |x| 3 with hx | hx
    · refine (Real.abs_sub_sin_le x).trans ?_
      rw [← sq_abs x]
      nlinarith [mul_nonneg (sq_nonneg |x|) (sub_nonneg.2 hx)]
    · have h5 := Real.abs_sin_le_one x
      have h6 : |x - Real.sin x| ≤ |x| + |Real.sin x| := abs_sub _ _
      rw [← sq_abs x]; nlinarith
  rw [e]
  have h5 : |Real.cos θ * (Real.cos x - 1)| ≤ x ^ 2 / 2 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)).trans h3
  have h6 : |Real.sin θ * (x - Real.sin x)| ≤ x ^ 2 / 2 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one _)).trans h4
  have h7 : |(Real.exp (v / 2) - 1) * Real.cos (θ + x)| ≤ v := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans h2
  refine (abs_add_le _ _).trans (add_le_add h7 ((abs_add_le _ _).trans ?_))
  linarith

theorem measurable_stepA (v : ℝ) : Measurable (stepA v) := by unfold stepA; fun_prop
theorem measurable_stepB (v : ℝ) : Measurable (stepB v) := by unfold stepB; fun_prop

namespace IsBrownianFamily

variable [Fintype ι] [DecidableEq ι]

theorem memLp_cos [IsFiniteMeasure P] (h : IsBrownianFamily W P) (c : Comb ι) (φ : ℝ) :
    MemLp (fun ω => Real.cos (φ + lin W c ω)) 2 P :=
  memLp_of_abs_le (C := 1) (Real.measurable_cos.comp
    ((h.measurable_lin c).const_add φ)).aestronglyMeasurable fun _ => Real.abs_cos_le_one _

theorem orth_incrL [IsProbabilityMeasure P] (h : IsBrownianFamily W P) {X : Ω → ℝ}
    (hX : MemLp X 2 P) (hort : ∀ i, TrigOrth P W i X) (t : Comb ι) (φ : ℝ) {u u' : ℝ≥0}
    (hu : u ≤ u') (hu1 : u' ≤ 1) (ht : ∀ x ∈ t, x.2.2 ≤ u) (c : Comb ι) :
    ∫ ω, X ω * (Real.cos (φ + lin W t ω) * lin W (incrL c u u') ω) ∂P = 0 := by
  have hint : ∀ d : Comb ι,
      Integrable (fun ω => X ω * (Real.cos (φ + lin W t ω) * lin W d ω)) P := fun d =>
    integrable_mul' hX (memLp_bdd_mul (C := 1) (h.memLp_cos t φ).aestronglyMeasurable
      (fun _ => Real.abs_cos_le_one _) (h.memLp d (by simp)))
  induction c with
  | nil => simp [incrL]
  | cons x c ih =>
    have h1 : incrL (x :: c) u u' = sinc x.1 x.2.1 (min x.2.2 u) (min x.2.2 u') ++ incrL c u u' := by
      simp [incrL]
    have e : ∀ ω, X ω * (Real.cos (φ + lin W t ω) * lin W (incrL (x :: c) u u') ω) =
        X ω * (Real.cos (φ + lin W t ω) *
          lin W (sinc x.1 x.2.1 (min x.2.2 u) (min x.2.2 u')) ω) +
        X ω * (Real.cos (φ + lin W t ω) * lin W (incrL c u u') ω) := by
      intro ω; rw [h1, lin_append]; ring
    simp_rw [e]
    rw [integral_add (hint _) (hint _), ih, add_zero]
    simp_rw [lin_sinc]
    rcases le_total x.2.2 u with hr | hr
    · simp [min_eq_left hr, min_eq_left (hr.trans hu)]
    · have h2 := hort x.2.1 t φ u (min x.2.2 u') (le_min hr hu) ((min_le_right _ _).trans hu1) ht
      rw [min_eq_right hr]
      have e2 : ∀ ω, X ω * (Real.cos (φ + lin W t ω) *
          (x.1 * (W x.2.1 (min x.2.2 u') ω - W x.2.1 u ω))) =
          x.1 * (X ω * (Real.cos (φ + lin W t ω) *
            (W x.2.1 (min x.2.2 u') ω - W x.2.1 u ω))) := fun ω => by ring
      simp_rw [e2]
      rw [integral_const_mul, h2, mul_zero]

theorem integral_stepA (h : IsBrownianFamily W P) (d : Comb ι) :
    ∫ ω, stepA (covC d d) (lin W d ω) ∂P = 0 := by
  have : IsProbabilityMeasure P := h.independent.isProbabilityMeasure
  unfold stepA
  rw [integral_sub (by
    simpa using ((h.memLp_cos d 0).integrable (by norm_num)).const_mul (Real.exp (covC d d / 2)))
    (integrable_const _), integral_const_mul, (h.integral_cos_sin_lin d).1, ← Real.exp_add]
  simp [neg_div]

theorem integral_stepB (h : IsBrownianFamily W P) (d : Comb ι) :
    ∫ ω, stepB (covC d d) (lin W d ω) ∂P = 0 := by
  have : IsProbabilityMeasure P := h.independent.isProbabilityMeasure
  have hs : Integrable (fun ω => Real.sin (lin W d ω)) P :=
    (memLp_of_abs_le (p := 1) (C := 1) (Real.measurable_sin.comp
      (h.measurable_lin d)).aestronglyMeasurable fun _ => Real.abs_sin_le_one _).integrable le_rfl
  unfold stepB
  rw [integral_sub ((h.memLp d (p := 1) (by simp)).integrable le_rfl) (hs.const_mul _),
    integral_const_mul, (h.integral_cos_sin_lin d).2, h.integral_lin]
  simp

/-- The fourth moment constant of the standard normal law. -/
theorem integral_pow_four (h : IsBrownianFamily W P) (d : Comb ι) :
    ∫ ω, lin W d ω ^ 4 ∂P = (∫ x, x ^ 4 ∂γ) * covC d d ^ 2 := by
  rw [h.integral_comp_lin d (f := fun x => x ^ 4) (by fun_prop)]
  simp_rw [mul_pow]
  rw [integral_const_mul, show √(covC d d) ^ 4 = (√(covC d d) ^ 2) ^ 2 by ring,
    Real.sq_sqrt (h.covC_self_nonneg d)]
  ring

theorem rep [IsProbabilityMeasure P] (h : IsBrownianFamily W P) {X : Ω → ℝ} (hX : MemLp X 2 P)
    (hm : AEStronglyMeasurable[past W 1] X P) (h0 : ∫ ω, X ω ∂P = 0)
    (hort : ∀ i, TrigOrth P W i X) : X =ᵐ[P] 0 := by
  refine trig_total h.measurable (hX.integrable (by norm_num)) hm fun c hc φ => ?_
  set Λ := (c.map fun x => |x.1|).sum with hΛ
  have hΛ0 : 0 ≤ Λ := List.sum_nonneg fun y hy => by
    obtain ⟨x, -, rfl⟩ := List.mem_map.1 hy
    exact abs_nonneg _
  set C4 := ∫ x, x ^ 4 ∂γ with hC4
  have hC40 : 0 ≤ C4 := integral_nonneg fun x => by positivity
  set J := ∫ ω, X ω * Real.cos (φ + lin W c ω) ∂P with hJ
  -- the bound at one resolution
  have key : ∀ N : ℕ, 1 ≤ N → Λ ^ 2 ≤ N →
      |J| ≤ nrm P X * √(Real.exp (Λ ^ 2) * ((2 + 2 * C4) * (Λ ^ 2) ^ 2) * (1 / N)) := by
    intro N hN hNΛ
    have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
    set u : ℕ → ℝ≥0 := fun k => (k : ℝ≥0) / N with hu
    have hu_mono : ∀ k, u k ≤ u (k + 1) := fun k => by
      simp only [hu]; gcongr; simp
    have hu_mono' : ∀ {j k}, j ≤ k → u j ≤ u k := fun hjk => by
      simp only [hu]; gcongr
    have hu_diff : ∀ k, ((u (k + 1) : ℝ≥0) : ℝ) - u k = 1 / N := fun k => by
      simp only [hu, NNReal.coe_div, NNReal.coe_natCast]; push_cast; ring
    have huN : ∀ k ≤ N, u k ≤ 1 := fun k hk => by
      simp only [hu]
      rw [div_le_one (by exact_mod_cast hN)]
      exact_mod_cast hk
    set d : ℕ → Comb ι := fun k => incrL c (u k) (u (k + 1)) with hd
    set v : ℕ → ℝ := fun k => covC (d k) (d k) with hv
    have hv0 : ∀ k, 0 ≤ v k := fun k => h.covC_self_nonneg _
    have hv1 : ∀ k, v k ≤ Λ ^ 2 / N := fun k => by
      have h1 := h.nrm_incrL_le c (hu_mono k)
      rw [hu_diff] at h1
      have h2 := pow_le_pow_left₀ (nrm_nonneg _) h1 2
      rw [h.nrm_lin, Real.sq_sqrt (hv0 k), mul_pow, Real.sq_sqrt (by positivity)] at h2
      calc v k ≤ _ := h2
        _ = _ := by ring
    have hv2 : ∀ k, v k ≤ 1 := fun k => (hv1 k).trans (by rwa [div_le_one hN0])
    set s : ℕ → ℝ := fun k => (∑ j ∈ Finset.range k, v j) / 2 with hs
    have hs0 : ∀ k, 0 ≤ s k := fun k => by
      have := Finset.sum_nonneg fun j (_ : j ∈ Finset.range k) => hv0 j
      simp only [hs]; positivity
    have hs1 : ∀ k ≤ N, s k ≤ Λ ^ 2 / 2 := fun k hk => by
      have h1 : ∑ j ∈ Finset.range k, v j ≤ ∑ _j ∈ Finset.range k, Λ ^ 2 / N :=
        Finset.sum_le_sum fun j _ => hv1 j
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h1
      have h2 : (k : ℝ) * (Λ ^ 2 / N) ≤ N * (Λ ^ 2 / N) := by gcongr
      have h3 : (N : ℝ) * (Λ ^ 2 / N) = Λ ^ 2 := by field_simp
      simp only [hs]; linarith
    set θ : ℕ → Ω → ℝ := fun k => lin W (truncL c (u k)) with hθ
    set D : ℕ → Ω → ℝ := fun k => lin W (d k) with hD
    have hDθ : ∀ k ω, D k ω = θ (k + 1) ω - θ k ω := fun k ω => lin_incrL c _ _ ω
    set ρ : ℕ → Ω → ℝ := fun k ω => Real.exp (s k) *
      (Real.cos (φ + θ k ω) * stepA (v k) (D k ω) + Real.sin (φ + θ k ω) * stepB (v k) (D k ω))
      with hρ
    have hDm : ∀ k, Measurable (D k) := fun k => h.measurable_lin _
    have hθm : ∀ k, Measurable (θ k) := fun k => h.measurable_lin _
    have hρm : ∀ k, Measurable (ρ k) := fun k =>
      (((Real.measurable_cos.comp ((hθm k).const_add φ)).mul
        ((measurable_stepA _).comp (hDm k))).add
        ((Real.measurable_sin.comp ((hθm k).const_add φ)).mul
        ((measurable_stepB _).comp (hDm k)))).const_mul _
    have hD4 : ∀ k, Integrable (fun ω => D k ω ^ 4) P := fun k => by
      have := (h.memLp (d k) (p := 4) (by simp)).integrable_norm_pow (by norm_num)
      refine this.congr (Eventually.of_forall fun ω => ?_)
      simp only [Real.norm_eq_abs, ENNReal.toReal_ofNat]
      exact Even.pow_abs (by decide) _
    have hgi : ∀ k, Integrable (fun ω => 2 * v k ^ 2 + 2 * D k ω ^ 4) P := fun k =>
      (integrable_const _).add ((hD4 k).const_mul 2)
    have hρb : ∀ k ω, ρ k ω ^ 2 ≤ Real.exp (s k) ^ 2 * (2 * v k ^ 2 + 2 * D k ω ^ 4) := by
      intro k ω
      have h1 := step_bound (hv0 k) (hv2 k) (φ + θ k ω) (D k ω)
      have h2 := sq_le_sq' (abs_le.1 h1).1 (abs_le.1 h1).2
      simp only [hρ, mul_pow]
      gcongr
      refine h2.trans ?_
      nlinarith [sq_nonneg (v k - D k ω ^ 2)]
    have hρL : ∀ k, MemLp (ρ k) 2 P := fun k => by
      rw [memLp_two_iff_integrable_sq (hρm k).aestronglyMeasurable]
      refine Integrable.mono' ((hgi k).const_mul (Real.exp (s k) ^ 2))
        ((hρm k).pow_const 2).aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact hρb k ω
    have hρ2 : ∀ k < N, ∫ ω, ρ k ω ^ 2 ∂P ≤
        Real.exp (Λ ^ 2) * ((2 + 2 * C4) * (Λ ^ 2 / N) ^ 2) := by
      intro k hk
      calc ∫ ω, ρ k ω ^ 2 ∂P
          ≤ ∫ ω, Real.exp (s k) ^ 2 * (2 * v k ^ 2 + 2 * D k ω ^ 4) ∂P :=
            integral_mono (hρL k).integrable_sq ((hgi k).const_mul _) (hρb k)
        _ = Real.exp (s k) ^ 2 * ((2 + 2 * C4) * v k ^ 2) := by
            rw [integral_const_mul, integral_add (integrable_const _) ((hD4 k).const_mul 2),
              integral_const_mul, integral_const_mul, show ∫ ω, D k ω ^ 4 ∂P = C4 * v k ^ 2 from
                h.integral_pow_four (d k)]
            simp; ring
        _ ≤ _ := by
            have h1 : Real.exp (s k) ^ 2 ≤ Real.exp (Λ ^ 2) := by
              rw [← Real.exp_nat_mul]; gcongr
              have := hs1 k hk.le; push_cast; linarith
            have := hv1 k
            have := hv0 k
            gcongr
    -- pairwise orthogonality
    have hpast : ∀ k, Measurable[past W (u k)] (θ k) := fun k =>
      measurable_past_lin _ fun x hx => mem_truncL_le hx
    have hind : ∀ k, Indep (past W (u k)) (MeasurableSpace.comap (D k) inferInstance) P := fun k =>
      h.indep_past (u k) (d k) fun c' hc' => covC_incrL_eq_zero c' c (hu_mono k) hc'
    have hρpast : ∀ j k, j < k → Measurable[past W (u k)] (ρ j) := by
      intro j k hjk
      have h1 : Measurable[past W (u k)] (θ j) := (hpast j).mono (past_mono (hu_mono' hjk.le)) le_rfl
      have h2 : Measurable[past W (u k)] (D j) := by
        have h3 : Measurable[past W (u k)] (θ (j + 1)) :=
          (hpast (j + 1)).mono (past_mono (hu_mono' hjk)) le_rfl
        have : D j = fun ω => θ (j + 1) ω - θ j ω := funext fun ω => hDθ j ω
        rw [this]; exact h3.sub h1
      exact (((Real.measurable_cos.comp (h1.const_add φ)).mul
        ((measurable_stepA _).comp h2)).add
        ((Real.measurable_sin.comp (h1.const_add φ)).mul
        ((measurable_stepB _).comp h2))).const_mul _
    have hAL : ∀ k, MemLp (fun ω => stepA (v k) (D k ω)) 2 P := fun k => by
      have := ((h.memLp_cos (d k) 0).const_mul (Real.exp (v k / 2))).sub (memLp_const (1 : ℝ))
      refine this.ae_eq (Eventually.of_forall fun ω => ?_)
      simp [stepA, hD]
    have hBL : ∀ k, MemLp (fun ω => stepB (v k) (D k ω)) 2 P := fun k => by
      have hs : MemLp (fun ω => Real.sin (D k ω)) 2 P :=
        memLp_of_abs_le (C := 1) (Real.measurable_sin.comp (hDm k)).aestronglyMeasurable
          fun _ => Real.abs_sin_le_one _
      exact (h.memLp (d k) (by simp)).sub (hs.const_mul (Real.exp (v k / 2)))
    have horth : ∀ j k, j < k → k < N → ∫ ω, ρ j ω * ρ k ω ∂P = 0 := by
      intro j k hjk _
      have mc : Measurable[past W (u k)] fun ω => Real.cos (φ + θ k ω) :=
        Real.measurable_cos.comp ((hpast k).const_add φ)
      have ms : Measurable[past W (u k)] fun ω => Real.sin (φ + θ k ω) :=
        Real.measurable_sin.comp ((hpast k).const_add φ)
      have hle1 := h.past_le (u k)
      have hle2 : MeasurableSpace.comap (D k) inferInstance ≤ mΩ := (hDm k).comap_le
      have e : ∀ ω, ρ j ω * ρ k ω = Real.exp (s k) *
          ((ρ j ω * Real.cos (φ + θ k ω)) * stepA (v k) (D k ω)) + Real.exp (s k) *
          ((ρ j ω * Real.sin (φ + θ k ω)) * stepB (v k) (D k ω)) := by
        intro ω; simp only [hρ]; ring
      have m1 : MemLp (fun ω => ρ j ω * Real.cos (φ + θ k ω)) 2 P := by
        have := memLp_bdd_mul (C := 1) (mc.mono hle1 le_rfl).aestronglyMeasurable
          (fun ω => Real.abs_cos_le_one _) (hρL j)
        simpa [mul_comm] using this
      have m2 : MemLp (fun ω => ρ j ω * Real.sin (φ + θ k ω)) 2 P := by
        have := memLp_bdd_mul (C := 1) (ms.mono hle1 le_rfl).aestronglyMeasurable
          (fun ω => Real.abs_sin_le_one _) (hρL j)
        simpa [mul_comm] using this
      simp_rw [e]
      rw [integral_add ((integrable_mul' m1 (hAL k)).const_mul _)
        ((integrable_mul' m2 (hBL k)).const_mul _), integral_const_mul, integral_const_mul,
        integral_mul_of_indep (f := fun ω => ρ j ω * Real.cos (φ + θ k ω))
          (g := fun ω => stepA (v k) (D k ω)) (hind k) hle1 hle2 ((hρpast j k hjk).mul mc)
          ((measurable_stepA (v k)).comp (comap_measurable (D k))),
        integral_mul_of_indep (f := fun ω => ρ j ω * Real.sin (φ + θ k ω))
          (g := fun ω => stepB (v k) (D k ω)) (hind k) hle1 hle2 ((hρpast j k hjk).mul ms)
          ((measurable_stepB (v k)).comp (comap_measurable (D k)))]
      have a1 : ∫ ω, stepA (v k) (D k ω) ∂P = 0 := h.integral_stepA (d k)
      have a2 : ∫ ω, stepB (v k) (D k ω) ∂P = 0 := h.integral_stepB (d k)
      simp only [Function.comp_def, a1, a2, mul_zero, add_zero]
    -- the telescoping sum
    have hYi : ∀ k, Integrable (fun ω => X ω * (Real.exp (s k) * Real.cos (φ + θ k ω))) P := fun k =>
      integrable_mul' hX ((h.memLp_cos _ φ).const_mul _)
    have hXρ : ∀ k, Integrable (fun ω => X ω * ρ k ω) P := fun k => integrable_mul' hX (hρL k)
    have hstep : ∀ k < N, ∫ ω, X ω * (Real.exp (s (k + 1)) * Real.cos (φ + θ (k + 1) ω)) ∂P =
        ∫ ω, X ω * (Real.exp (s k) * Real.cos (φ + θ k ω)) ∂P + ∫ ω, X ω * ρ k ω ∂P := by
      intro k hk
      have h1 := h.orth_incrL hX hort (truncL c (u k)) (φ - Real.pi / 2) (hu_mono k)
        (huN (k + 1) hk) (fun x hx => mem_truncL_le hx) c
      have e1 : ∀ ω, X ω * (Real.cos (φ - Real.pi / 2 + lin W (truncL c (u k)) ω) *
          lin W (incrL c (u k) (u (k + 1))) ω) = X ω * (Real.sin (φ + θ k ω) * D k ω) := by
        intro ω
        rw [show φ - Real.pi / 2 + lin W (truncL c (u k)) ω = (φ + θ k ω) - Real.pi / 2 by
          simp only [hθ]; ring, Real.cos_sub_pi_div_two]
      simp_rw [e1] at h1
      have hi : Integrable (fun ω => X ω * (Real.sin (φ + θ k ω) * D k ω)) P :=
        integrable_mul' hX (memLp_bdd_mul (C := 1)
          (Real.measurable_sin.comp ((hθm k).const_add φ)).aestronglyMeasurable
          (fun _ => Real.abs_sin_le_one _) (h.memLp (d k) (by simp)))
      have e2 : ∀ ω, X ω * (Real.exp (s (k + 1)) * Real.cos (φ + θ (k + 1) ω)) =
          (X ω * (Real.exp (s k) * Real.cos (φ + θ k ω)) + X ω * ρ k ω) -
            Real.exp (s k) * (X ω * (Real.sin (φ + θ k ω) * D k ω)) := by
        intro ω
        have a1 : s (k + 1) = s k + v k / 2 := by
          simp only [hs, Finset.sum_range_succ]; ring
        have a2 : φ + θ (k + 1) ω = (φ + θ k ω) + D k ω := by rw [hDθ]; ring
        rw [a1, a2, Real.exp_add, Real.cos_add]
        simp only [hρ, stepA, stepB]; ring
      simp_rw [e2]
      have hs : Integrable (fun ω => X ω * (Real.exp (s k) * Real.cos (φ + θ k ω)) + X ω * ρ k ω) P :=
        (hYi k).add (hXρ k)
      rw [integral_sub hs (hi.const_mul _), integral_const_mul, h1, mul_zero,
        sub_zero]
      exact integral_add (hYi k) (hXρ k)
    have htel : ∀ k ≤ N, ∫ ω, X ω * (Real.exp (s k) * Real.cos (φ + θ k ω)) ∂P =
        ∫ ω, X ω * (Real.exp (s 0) * Real.cos (φ + θ 0 ω)) ∂P +
          ∑ j ∈ Finset.range k, ∫ ω, X ω * ρ j ω ∂P := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        intro hk
        rw [hstep k (by omega), ih (by omega), Finset.sum_range_succ]; ring
    have hstart : ∫ ω, X ω * (Real.exp (s 0) * Real.cos (φ + θ 0 ω)) ∂P = 0 := by
      have hz : ∀ᵐ ω ∂P, θ 0 ω = 0 := by
        have h1 : ∀ᵐ ω ∂P, ∀ i, W i 0 ω = 0 := ae_all_iff.2 fun i =>
          (h.brownian i).toIsPreBrownianReal.eval_zero_ae_eq_zero
        filter_upwards [h1] with ω hω
        simp only [hθ, truncL, lin, List.map_map]
        apply List.sum_eq_zero
        intro y hy
        obtain ⟨x, -, rfl⟩ := List.mem_map.1 hy
        simp [hu, hω]
      have : ∀ᵐ ω ∂P, X ω * (Real.exp (s 0) * Real.cos (φ + θ 0 ω)) =
          (Real.exp (s 0) * Real.cos φ) * X ω := by
        filter_upwards [hz] with ω hω
        rw [hω, add_zero]; ring
      rw [integral_congr_ae this, integral_const_mul, h0, mul_zero]
    have hend : ∫ ω, X ω * (Real.exp (s N) * Real.cos (φ + θ N ω)) ∂P = Real.exp (s N) * J := by
      have huN1 : u N = 1 := by
        simp only [hu]; exact div_self (by exact_mod_cast hN0.ne')
      have : truncL c (u N) = c := by
        rw [huN1, truncL]
        conv_rhs => rw [← List.map_id c]
        refine List.map_congr_left fun x hx => ?_
        simp [min_eq_left (hc x hx)]
      rw [hJ, ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
      simp only [hθ, this]; ring
    have h1 := htel N le_rfl
    rw [hstart, zero_add, hend, ← integral_finsetSum _ fun k _ => hXρ k] at h1
    simp_rw [← Finset.mul_sum] at h1
    have h2 := abs_integral_mul_le hX (memLp_finsetSum (Finset.range N) fun k _ => hρL k)
    rw [← h1, abs_mul, abs_of_pos (Real.exp_pos _)] at h2
    have h3 : |J| ≤ Real.exp (s N) * |J| :=
      le_mul_of_one_le_left (abs_nonneg _) (Real.one_le_exp (hs0 N))
    refine h3.trans (h2.trans ?_)
    refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (nrm_nonneg _)
    rw [integral_sq_sum_orth N ρ (fun k _ => hρL k) horth]
    refine (Finset.sum_le_sum fun k hk => hρ2 k (Finset.mem_range.1 hk)).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp
  -- let the resolution tend to infinity
  have hlim : Tendsto (fun N : ℕ => nrm P X *
      √(Real.exp (Λ ^ 2) * ((2 + 2 * C4) * (Λ ^ 2) ^ 2) * (1 / N))) atTop (𝓝 0) := by
    have h1 := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul
      (Real.exp (Λ ^ 2) * ((2 + 2 * C4) * (Λ ^ 2) ^ 2))
    have h2 := ((Real.continuous_sqrt.tendsto _).comp h1).const_mul (nrm P X)
    simpa using h2
  have hle : |J| ≤ 0 := by
    refine ge_of_tendsto hlim ?_
    obtain ⟨N0, hN0⟩ := exists_nat_ge (Λ ^ 2)
    filter_upwards [eventually_ge_atTop (max 1 N0)] with N hN
    exact key N ((le_max_left _ _).trans hN)
      (hN0.trans (by exact_mod_cast (le_max_right _ _).trans hN))
  exact abs_nonpos_iff.1 hle

end IsBrownianFamily

end MartingalePowerUnknownTickSizesSynthesis
