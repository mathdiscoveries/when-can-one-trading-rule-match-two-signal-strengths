/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import MartingalePowerUnknownTickSizesSynthesis.Rep
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.AEMeasurable

/-!
# Which functions are stochastic integrals

A square-integrable function of the paths up to time one is an integral against the coordinates in
`S` exactly when it has mean zero and is orthogonal to the elementary integrals against the other
coordinates.
-/

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace MartingalePowerUnknownTickSizesSynthesis

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {ι : Type*} {W : ι → ℝ≥0 → Ω → ℝ}

/-- The σ-algebra of the increments after time `u` of the coordinates in `S`. -/
@[reducible] def fut (W : ι → ℝ≥0 → Ω → ℝ) (S : Set ι) (u : ℝ≥0) : MeasurableSpace Ω :=
  ⨆ p : S × Set.Ici u, MeasurableSpace.comap (fun ω => W p.1 p.2 ω - W p.1 u ω) inferInstance

theorem measurable_fut {S : Set ι} {i : ι} (hi : i ∈ S) {u a b : ℝ≥0} (ha : u ≤ a) (hb : u ≤ b) :
    Measurable[fut W S u] fun ω => W i b ω - W i a ω := by
  have h1 : ∀ r, u ≤ r → Measurable[fut W S u] fun ω => W i r ω - W i u ω := fun r hr => by
    refine Measurable.mono (comap_measurable _) ?_ le_rfl
    exact le_iSup (fun p : S × Set.Ici u =>
      MeasurableSpace.comap (fun ω => W p.1 p.2 ω - W p.1 u ω) inferInstance) (⟨i, hi⟩, ⟨r, hr⟩)
  have : (fun ω => W i b ω - W i a ω) =
      fun ω => (W i b ω - W i u ω) - (W i a ω - W i u ω) := by ext ω; ring
  rw [this]
  exact (h1 b hb).sub (h1 a ha)

theorem measurable_past_cos {c : Comb ι} (φ : ℝ) {a : ℝ≥0} (hc : ∀ x ∈ c, x.2.2 ≤ a) :
    Measurable[past W a] fun ω => Real.cos (φ + lin W c ω) :=
  Real.measurable_cos.comp ((measurable_past_lin c hc).const_add φ)

theorem aesm_past_const (a : ℝ≥0) (c : ℝ) : AEStronglyMeasurable[past W a] (fun _ : Ω => c) P :=
  (@measurable_const _ _ _ (past W a) c).stronglyMeasurable.aestronglyMeasurable

/-- Elementary integrals with trigonometric coefficients against the coordinates in `S`. -/
def trigSpan (W : ι → ℝ≥0 → Ω → ℝ) (S : Set ι) : Submodule ℝ (Ω → ℝ) :=
  Submodule.span ℝ {I | ∃ (c : Comb ι) (φ : ℝ) (i : ι) (a b : ℝ≥0), i ∈ S ∧ a ≤ b ∧ b ≤ 1 ∧
    (∀ x ∈ c, x.2.2 ≤ a) ∧ I = fun ω => Real.cos (φ + lin W c ω) * (W i b ω - W i a ω)}

/-- Elementary integrals with bounded coefficients against the coordinates in `S`. -/
def elemSpan (W : ι → ℝ≥0 → Ω → ℝ) (S : Set ι) : Submodule ℝ (Ω → ℝ) :=
  Submodule.span ℝ {I | ∃ (i : ι) (a b : ℝ≥0) (G : Ω → ℝ), i ∈ S ∧ a ≤ b ∧ b ≤ 1 ∧
    Measurable[past W a] G ∧ (∃ C, ∀ ω, |G ω| ≤ C) ∧ I = fun ω => G ω * (W i b ω - W i a ω)}

theorem trigSpan_le (S : Set ι) : trigSpan W S ≤ elemSpan W S := by
  refine Submodule.span_mono ?_
  rintro I ⟨c, φ, i, a, b, hi, hab, hb, hc, rfl⟩
  exact ⟨i, a, b, _, hi, hab, hb, Real.measurable_cos.comp
    ((measurable_past_lin c hc).const_add φ), ⟨1, fun ω => Real.abs_cos_le_one _⟩, rfl⟩

namespace IsBrownianFamily

variable [Fintype ι] [DecidableEq ι]

theorem fut_le (h : IsBrownianFamily W P) (S : Set ι) (u : ℝ≥0) : fut W S u ≤ mΩ :=
  iSup_le fun _ => ((h.measurable _ _).sub (h.measurable _ _)).comap_le

/-- The past up to `u` together with the later increments of the coordinates in `S` is independent
of the later increments of the other coordinates. -/
theorem indep_fut (h : IsBrownianFamily W P) (S : Set ι) (u : ℝ≥0) :
    Indep (past W u ⊔ fut W S u) (fut W Sᶜ u) P := by
  have h1 := h.indep_gen (S := (ι × Set.Iic u) ⊕ (S × Set.Ici u)) (T := ↥(Sᶜ) × Set.Ici u)
    (Sum.elim (fun p => [(1, p.1, p.2.1)]) fun p => sinc 1 p.1 u p.2.1) (fun p => sinc 1 p.1 u p.2.1)
    (by
      rintro (s | s) t
      · refine covC_sinc_eq_zero _ _ _ _ _ fun x hx _ => ?_
        simp only [Sum.elim_inl, List.mem_singleton] at hx
        rw [hx]
        have h2 : (s.2.1 : ℝ≥0) ≤ u := s.2.2
        rw [min_eq_left h2, min_eq_left (h2.trans t.2.2)]
      · refine covC_sinc_eq_zero _ _ _ _ _ fun x hx hxi => ?_
        exfalso
        simp only [Sum.elim_inr, sinc, List.mem_cons, List.not_mem_nil, or_false] at hx
        have : x.2.1 = s.1.1 := by rcases hx with rfl | rfl <;> rfl
        exact t.1.2 (by rw [← hxi, this]; exact s.1.2))
  refine indep_of_indep_of_le_left (indep_of_indep_of_le_right h1 ?_) ?_
  · refine iSup_le fun p => ?_
    refine le_trans (le_of_eq ?_) (le_iSup _ p)
    congr 1; ext ω; simp [lin_sinc]
  · refine sup_le (iSup_le fun i => iSup_le fun r => ?_) (iSup_le fun p => ?_)
    · refine le_trans (le_of_eq ?_) (le_iSup _ (Sum.inl (i, r)))
      congr 1; ext ω; simp
    · refine le_trans (le_of_eq ?_) (le_iSup _ (Sum.inr p))
      congr 1; ext ω; simp [lin_sinc]

theorem indep_past_fut (h : IsBrownianFamily W P) (u : ℝ≥0) :
    Indep (past W u) (fut W Set.univ u) P := by
  have h1 := h.indep_fut ∅ u
  rw [Set.compl_empty] at h1
  exact indep_of_indep_of_le_left h1 le_sup_left

theorem integral_inc (h : IsBrownianFamily W P) (i : ι) (a b : ℝ≥0) :
    ∫ ω, (W i b ω - W i a ω) ∂P = 0 := by
  simp_rw [← lin_incC]; exact h.integral_lin _

theorem memLp_inc (h : IsBrownianFamily W P) (i : ι) (a b : ℝ≥0) {p : ℝ≥0∞} (hp : p ≠ ∞) :
    MemLp (fun ω => W i b ω - W i a ω) p P := by
  have := h.memLp (incC i a b) hp
  exact this.ae_eq (Eventually.of_forall fun ω => lin_incC i a b ω)

theorem integral_inc_sq (h : IsBrownianFamily W P) (i : ι) {a b : ℝ≥0} (hab : a ≤ b) :
    ∫ ω, (W i b ω - W i a ω) ^ 2 ∂P = b - a := by
  have h1 := h.integral_lin_mul (incC i a b) (incC i a b)
  simp_rw [lin_incC] at h1
  simp_rw [pow_two]
  rw [h1]
  simp only [covC, incC, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ite_true,
    min_self, min_eq_left hab, min_eq_right hab]
  ring

/-- A function of the past times a later increment has mean zero. -/
theorem integral_past_mul_inc (h : IsBrownianFamily W P) {i : ι} {a b : ℝ≥0} (hab : a ≤ b)
    {G : Ω → ℝ} (hG : Measurable[past W a] G) : ∫ ω, G ω * (W i b ω - W i a ω) ∂P = 0 := by
  rw [integral_mul_of_indep (h.indep_past_fut a) (h.past_le a) (h.fut_le _ a) hG
    (measurable_fut (Set.mem_univ i) le_rfl hab), h.integral_inc, mul_zero]

theorem memLp_past_mul_inc (h : IsBrownianFamily W P) {i : ι} {a b : ℝ≥0} (hab : a ≤ b)
    {G : Ω → ℝ} (hG : Measurable[past W a] G) (hG2 : MemLp G 2 P) :
    MemLp (fun ω => G ω * (W i b ω - W i a ω)) 2 P ∧
      ∫ ω, (G ω * (W i b ω - W i a ω)) ^ 2 ∂P = (∫ ω, G ω ^ 2 ∂P) * (b - a) := by
  have m1 := hG.mono (h.past_le a) le_rfl
  have m2 := (h.measurable i b).sub (h.measurable i a)
  have hG' : Measurable[past W a] fun ω => G ω ^ 2 := hG.pow_const 2
  have hi : Measurable[fut W Set.univ a] fun ω => (W i b ω - W i a ω) ^ 2 :=
    (measurable_fut (Set.mem_univ i) le_rfl hab).pow_const 2
  have hind : IndepFun (fun ω => G ω ^ 2) (fun ω => (W i b ω - W i a ω) ^ 2) P :=
    indep_of_indep_of_le_left (indep_of_indep_of_le_right (h.indep_past_fut a) hi.comap_le)
      hG'.comap_le
  have h1 : Integrable (fun ω => (G ω * (W i b ω - W i a ω)) ^ 2) P := by
    have := hind.integrable_mul hG2.integrable_sq (h.memLp_inc i a b (by simp)).integrable_sq
    refine this.congr (Eventually.of_forall fun ω => ?_)
    simp [mul_pow]
  refine ⟨(memLp_two_iff_integrable_sq (m1.mul m2).aestronglyMeasurable).2 h1, ?_⟩
  simp_rw [mul_pow]
  rw [integral_mul_of_indep (h.indep_past_fut a) (h.past_le a) (h.fut_le _ a) hG' hi,
    h.integral_inc_sq i hab]

/-- Elementary integrals against different coordinates are orthogonal. -/
theorem elem_orth (h : IsBrownianFamily W P) {i j : ι} (hij : i ≠ j) {a b a' b' : ℝ≥0}
    (hab : a ≤ b) (hab' : a' ≤ b') {G G' : Ω → ℝ} (hG : Measurable[past W a] G)
    (hG' : Measurable[past W a'] G') {C C' : ℝ} (hC : ∀ ω, |G ω| ≤ C) (hC' : ∀ ω, |G' ω| ≤ C') :
    ∫ ω, (G ω * (W i b ω - W i a ω)) * (G' ω * (W j b' ω - W j a' ω)) ∂P = 0 := by
  have : IsProbabilityMeasure P := h.independent.isProbabilityMeasure
  -- it is enough to treat `a ≤ a'`
  have key : ∀ {i j : ι} (_ : i ≠ j) {a b a' b' : ℝ≥0} (_ : a ≤ b) (_ : a' ≤ b') {G G' : Ω → ℝ}
      (_ : Measurable[past W a] G) (_ : Measurable[past W a'] G') {C C' : ℝ}
      (_ : ∀ ω, |G ω| ≤ C) (_ : ∀ ω, |G' ω| ≤ C') (_ : a ≤ a'),
      ∫ ω, (G ω * (W i b ω - W i a ω)) * (G' ω * (W j b' ω - W j a' ω)) ∂P = 0 := by
    intro i j hij a b a' b' hab hab' G G' hG hG' C C' hC hC' haa
    have hGa := hG.mono (past_mono haa) le_rfl
    have hL : ∀ {G : Ω → ℝ} {C : ℝ} {a b : ℝ≥0} {i : ι}, a ≤ b → Measurable[past W a] G →
        (∀ ω, |G ω| ≤ C) → MemLp (fun ω => G ω * (W i b ω - W i a ω)) 2 P := fun hab hG hC =>
      (h.memLp_past_mul_inc hab hG
        (memLp_of_abs_le (hG.mono (h.past_le _) le_rfl).aestronglyMeasurable hC)).1
    set r := min b a' with hr
    have hra : r ≤ a' := min_le_right _ _
    have har : a ≤ r := le_min hab haa
    have e : ∀ ω, (G ω * (W i b ω - W i a ω)) * (G' ω * (W j b' ω - W j a' ω)) =
        (G ω * (W i r ω - W i a ω)) * (G' ω * (W j b' ω - W j a' ω)) +
        (G ω * (W i b ω - W i r ω)) * (G' ω * (W j b' ω - W j a' ω)) := fun ω => by ring
    simp_rw [e]
    have i1 := integrable_mul' (hL har hG hC (i := i)) (hL hab' hG' hC' (i := j))
    have i2 := integrable_mul' (hL (min_le_left _ _ : r ≤ b)
      (hG.mono (past_mono har) le_rfl) hC (i := i)) (hL hab' hG' hC' (i := j))
    rw [integral_add i1 i2]
    have z1 : ∫ ω, (G ω * (W i r ω - W i a ω)) * (G' ω * (W j b' ω - W j a' ω)) ∂P = 0 := by
      simp_rw [← mul_assoc]
      refine h.integral_past_mul_inc hab' ((hGa.mul ?_).mul hG')
      exact (measurable_past i hra).sub (measurable_past i (haa))
    rw [z1, zero_add]
    rcases le_total b a' with hb | hb
    · rw [min_eq_left hb]; simp
    · rw [min_eq_right hb]
      have e2 : ∀ ω, (G ω * (W i b ω - W i a' ω)) * (G' ω * (W j b' ω - W j a' ω)) =
          (G ω * G' ω) * ((W i b ω - W i a' ω) * (W j b' ω - W j a' ω)) := fun ω => by ring
      simp_rw [e2]
      rw [integral_mul_of_indep (f := fun ω => G ω * G' ω)
        (g := fun ω => (W i b ω - W i a' ω) * (W j b' ω - W j a' ω))
        (h.indep_past_fut a') (h.past_le a') (h.fut_le _ a')
        (hGa.mul hG') ((measurable_fut (Set.mem_univ i) le_rfl hb).mul
          (measurable_fut (Set.mem_univ j) le_rfl hab'))]
      have h3 := h.integral_lin_mul (sinc 1 i a' b) (sinc 1 j a' b')
      rw [covC_sinc_eq_zero _ _ _ _ _ (fun x hx hxj => by
        exfalso
        simp only [sinc, List.mem_cons, List.not_mem_nil, or_false] at hx
        have : x.2.1 = i := by rcases hx with rfl | rfl <;> rfl
        exact hij (this.symm.trans hxj))] at h3
      simp_rw [lin_sinc, one_mul] at h3
      rw [h3, mul_zero]
  rcases le_total a a' with haa | haa
  · exact key hij hab hab' hG hG' hC hC' haa
  · have := key hij.symm hab' hab hG' hG hC' hC haa
    simp_rw [mul_comm (G _ * _)]
    exact this

theorem memLp_elemSpan (h : IsBrownianFamily W P) {S : Set ι} {I : Ω → ℝ} (hI : I ∈ elemSpan W S) :
    MemLp I 2 P := by
  have : IsProbabilityMeasure P := h.independent.isProbabilityMeasure
  induction hI using Submodule.span_induction with
  | mem I hI =>
    obtain ⟨i, a, b, G, -, hab, -, hG, ⟨C, hC⟩, rfl⟩ := hI
    exact (h.memLp_past_mul_inc hab hG
      (memLp_of_abs_le (hG.mono (h.past_le _) le_rfl).aestronglyMeasurable hC)).1
  | zero => exact MemLp.zero
  | add x y _ _ hx hy => exact hx.add hy
  | smul a x _ hx => exact hx.const_smul a

theorem measurable_elemSpan (h : IsBrownianFamily W P) {S : Set ι} {I : Ω → ℝ}
    (hI : I ∈ elemSpan W S) : Measurable[past W 1] I := by
  induction hI using Submodule.span_induction with
  | mem I hI =>
    obtain ⟨i, a, b, G, -, hab, hb, hG, -, rfl⟩ := hI
    exact (hG.mono (past_mono (hab.trans hb)) le_rfl).mul
      ((measurable_past i hb).sub (measurable_past i (hab.trans hb)))
  | zero => exact @measurable_const _ _ _ (past W 1) (0 : ℝ)
  | add x y _ _ hx hy => exact hx.add hy
  | smul a x _ hx => exact hx.const_mul a

/-- A function orthogonal to all generators is orthogonal to the span. -/
theorem integral_mul_elemSpan (h : IsBrownianFamily W P) {S : Set ι} {X : Ω → ℝ} (hX : MemLp X 2 P)
    (h0 : ∀ i ∈ S, ∀ (a b : ℝ≥0) (G : Ω → ℝ), a ≤ b → b ≤ 1 → Measurable[past W a] G →
      (∃ C, ∀ ω, |G ω| ≤ C) → ∫ ω, X ω * (G ω * (W i b ω - W i a ω)) ∂P = 0)
    {I : Ω → ℝ} (hI : I ∈ elemSpan W S) : ∫ ω, X ω * I ω ∂P = 0 := by
  induction hI using Submodule.span_induction with
  | mem I hI =>
    obtain ⟨i, a, b, G, hi, hab, hb, hG, hC, rfl⟩ := hI
    exact h0 i hi a b G hab hb hG hC
  | zero => simp
  | add x y hx hy ihx ihy =>
    simp_rw [Pi.add_apply, mul_add]
    rw [integral_add (integrable_mul' hX (h.memLp_elemSpan hx))
      (integrable_mul' hX (h.memLp_elemSpan hy)), ihx, ihy, add_zero]
  | smul a x _ ih =>
    simp_rw [Pi.smul_apply, smul_eq_mul, mul_left_comm (X _) a]
    rw [integral_const_mul, ih, mul_zero]

end IsBrownianFamily

/-- `X` is a mean-square limit of elementary integrals against the coordinates in `S`. -/
def IsInt (P : Measure Ω) (W : ι → ℝ≥0 → Ω → ℝ) (S : Set ι) (X : Ω → ℝ) : Prop :=
  MemLp X 2 P ∧ ∀ ε > 0, ∃ I ∈ elemSpan W S, nrm P (fun ω => X ω - I ω) < ε

/-- Orthogonality passes to mean-square limits. -/
theorem integral_mul_eq_zero_of_approx {X H : Ω → ℝ} (hX : MemLp X 2 P) (hH : MemLp H 2 P)
    (ha : ∀ ε > 0, ∃ I : Ω → ℝ, MemLp I 2 P ∧ nrm P (fun ω => X ω - I ω) < ε ∧
      ∫ ω, H ω * I ω ∂P = 0) : ∫ ω, H ω * X ω ∂P = 0 := by
  rw [← abs_nonpos_iff]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨I, hI, h1, h2⟩ := ha (ε / (nrm P H + 1)) (div_pos hε (by have := nrm_nonneg (P := P) H; linarith))
  have h3 : ∫ ω, H ω * X ω ∂P = ∫ ω, H ω * (X ω - I ω) ∂P := by
    simp_rw [mul_sub]
    rw [integral_sub (integrable_mul' hH hX) (integrable_mul' hH hI), h2, sub_zero]
  rw [h3, zero_add]
  refine (abs_integral_mul_le hH (hX.sub hI)).trans ?_
  have h4 := nrm_nonneg (P := P) H
  calc nrm P H * nrm P (fun ω => X ω - I ω) ≤ (nrm P H + 1) * (ε / (nrm P H + 1)) := by
        refine mul_le_mul (by linarith) h1.le (nrm_nonneg _) (by linarith)
    _ = ε := by field_simp

end MartingalePowerUnknownTickSizesSynthesis
