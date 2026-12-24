/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import MartingalePowerUnknownTickSizesSynthesis.Ito

/-!
# The orthogonal characterization of stochastic integrals
-/

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace MartingalePowerUnknownTickSizesSynthesis

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {ι : Type*} {W : ι → ℝ≥0 → Ω → ℝ}

/-- The classes in `L²` of the elementary integrals with trigonometric coefficients. -/
def trigLp (P : Measure Ω) (W : ι → ℝ≥0 → Ω → ℝ) (S : Set ι) : Submodule ℝ (Lp ℝ 2 P) where
  carrier := {g | ∃ I ∈ trigSpan W S, g =ᵐ[P] I}
  add_mem' := by
    rintro f g ⟨I, hI, hfI⟩ ⟨J, hJ, hgJ⟩
    exact ⟨I + J, Submodule.add_mem _ hI hJ, (Lp.coeFn_add f g).trans (hfI.add hgJ)⟩
  zero_mem' := ⟨0, Submodule.zero_mem _, Lp.coeFn_zero _ _ _⟩
  smul_mem' := by
    rintro a f ⟨I, hI, hfI⟩
    exact ⟨a • I, Submodule.smul_mem _ a hI, (Lp.coeFn_smul a f).trans (hfI.const_smul a)⟩

theorem nrm_coe (f : Lp ℝ 2 P) : nrm P f = ‖f‖ := by
  rw [← norm_toLp (Lp.memLp f), Lp.toLp_coeFn]

theorem inner_eq (f g : Lp ℝ 2 P) : inner ℝ f g = ∫ ω, g ω * f ω ∂P := by
  rw [L2.inner_def]; rfl

namespace IsBrownianFamily

variable [Fintype ι] [DecidableEq ι]

theorem memLp_trig (h : IsBrownianFamily W P) (c : Comb ι) (φ : ℝ) (i : ι) (a b : ℝ≥0) :
    MemLp (fun ω => Real.cos (φ + lin W c ω) * (W i b ω - W i a ω)) 2 P := by
  have : IsProbabilityMeasure P := h.independent.isProbabilityMeasure
  exact memLp_bdd_mul (C := 1) (h.memLp_cos c φ).aestronglyMeasurable
    (fun _ => Real.abs_cos_le_one _) (h.memLp_inc i a b (by simp))

/-- A function with mean zero that is orthogonal to the integrals against the other coordinates is
a limit of elementary integrals with trigonometric coefficients. -/
theorem approx_of_orth (h : IsBrownianFamily W P) (S : Set ι) {X : Ω → ℝ} (hX : MemLp X 2 P)
    (hm : AEStronglyMeasurable[past W 1] X P) (h0 : ∫ ω, X ω ∂P = 0)
    (ho : ∀ i ∉ S, TrigOrth P W i X) :
    ∀ ε > 0, ∃ I ∈ trigSpan W S, nrm P (fun ω => X ω - I ω) < ε := by
  have : IsProbabilityMeasure P := h.independent.isProbabilityMeasure
  set K := (trigLp P W S).topologicalClosure with hK
  have : CompleteSpace K := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  obtain ⟨y, hy, z, hz, hxyz⟩ := K.exists_add_mem_mem_orthogonal (hX.toLp X)
  -- elements of `K` are approximated by elementary integrals
  have happ : ∀ y ∈ K, ∀ ε > 0, ∃ I ∈ trigSpan W S, nrm P (fun ω => y ω - I ω) < ε := by
    intro y hy ε hε
    have h1 : y ∈ closure (trigLp P W S : Set (Lp ℝ 2 P)) := by
      rw [← Submodule.topologicalClosure_coe]; exact hy
    obtain ⟨g, ⟨I, hI, hgI⟩, hg⟩ := Metric.mem_closure_iff.1 h1 ε hε
    refine ⟨I, hI, ?_⟩
    rw [dist_eq_norm, ← nrm_coe] at hg
    refine lt_of_eq_of_lt (nrm_congr ?_) hg
    filter_upwards [hgI, Lp.coeFn_sub y g] with ω h2 h3
    rw [h3, Pi.sub_apply, h2]
  have hKo : ∀ H : Ω → ℝ, MemLp H 2 P → (∀ I ∈ trigSpan W S, ∫ ω, H ω * I ω ∂P = 0) →
      ∫ ω, H ω * y ω ∂P = 0 := fun H hH hHI => by
    refine integral_mul_eq_zero_of_approx (Lp.memLp y) hH fun ε hε => ?_
    obtain ⟨I, hI, h1⟩ := happ y hy ε hε
    exact ⟨I, h.memLp_elemSpan (trigSpan_le S hI), h1, hHI I hI⟩
  have hx := hX.coeFn_toLp
  have hzxy : z =ᵐ[P] fun ω => X ω - y ω := by
    have h1 : z = hX.toLp X - y := by rw [hxyz]; abel
    rw [h1]
    filter_upwards [Lp.coeFn_sub (hX.toLp X) y, hx] with ω h2 h3
    rw [h2, Pi.sub_apply, h3]
  have hzint : ∀ H : Ω → ℝ, MemLp H 2 P →
      ∫ ω, z ω * H ω ∂P = ∫ ω, X ω * H ω ∂P - ∫ ω, H ω * y ω ∂P := fun H hH => by
    rw [← integral_sub (integrable_mul' hX hH) (integrable_mul' hH (Lp.memLp y))]
    refine integral_congr_ae (hzxy.mono fun ω h1 => ?_)
    simp only [h1]; ring
  have hz0 : z =ᵐ[P] 0 := by
    refine h.rep (Lp.memLp z) ?_ ?_ fun i => ?_
    · have h1 : AEStronglyMeasurable[past W 1] y P := by
        have hcl := isClosed_aestronglyMeasurable (F := ℝ) (p := 2) (μ := P) (h.past_le 1)
        have hsub : (trigLp P W S : Set (Lp ℝ 2 P)) ⊆
            {f : Lp ℝ 2 P | AEStronglyMeasurable[past W 1] f P} := by
          rintro g ⟨I, hI, hgI⟩
          exact ((h.measurable_elemSpan (trigSpan_le S hI)).stronglyMeasurable.aestronglyMeasurable).congr
            hgI.symm
        have h2 := closure_minimal hsub hcl
        rw [← Submodule.topologicalClosure_coe] at h2
        exact h2 hy
      exact (hm.sub h1).congr hzxy.symm
    · have h1 := hzint (fun _ => 1) (memLp_const 1)
      simp only [mul_one, h0] at h1
      rw [h1, hKo (fun _ => 1) (memLp_const 1), sub_zero]
      intro I hI
      refine h.integral_mul_elemSpan (memLp_const 1) (fun i _ a b G hab _ hG _ => ?_)
        (trigSpan_le S hI)
      simp_rw [one_mul]
      exact h.integral_past_mul_inc hab hG
    · intro c φ a b hab hb hc
      have hL := h.memLp_trig c φ i a b
      by_cases hi : i ∈ S
      · have h1 : hL.toLp _ ∈ K := by
          refine Submodule.le_topologicalClosure _ ?_
          exact ⟨_, Submodule.subset_span ⟨c, φ, i, a, b, hi, hab, hb, hc, rfl⟩, hL.coeFn_toLp⟩
        have h2 := (Submodule.mem_orthogonal K z).1 hz _ h1
        rw [inner_eq] at h2
        rw [← h2]
        refine integral_congr_ae (hL.coeFn_toLp.mono fun ω h3 => ?_)
        simp only [h3]
      · rw [hzint _ hL, ho i hi c φ a b hab hb hc, hKo _ hL, sub_zero]
        intro I hI
        refine h.integral_mul_elemSpan hL (fun j hj a' b' G hab' _ hG hC => ?_) (trigSpan_le S hI)
        obtain ⟨C, hC⟩ := hC
        exact h.elem_orth (fun hij => hi (by rw [hij]; exact hj)) hab hab'
          (Real.measurable_cos.comp ((measurable_past_lin c hc).const_add φ)) hG
          (fun ω => Real.abs_cos_le_one _) hC
  intro ε hε
  obtain ⟨I, hI, h1⟩ := happ y hy ε hε
  refine ⟨I, hI, lt_of_eq_of_lt (nrm_congr ?_) h1⟩
  filter_upwards [hzxy, hz0] with ω h2 h3
  rw [h3] at h2
  have : X ω = y ω := by rw [Pi.zero_apply] at h2; linarith
  rw [this]

theorem isInt_of_orth (h : IsBrownianFamily W P) (S : Set ι) {X : Ω → ℝ} (hX : MemLp X 2 P)
    (hm : AEStronglyMeasurable[past W 1] X P) (h0 : ∫ ω, X ω ∂P = 0)
    (ho : ∀ i ∉ S, TrigOrth P W i X) : IsInt P W S X :=
  ⟨hX, fun ε hε => by
    obtain ⟨I, hI, h1⟩ := h.approx_of_orth S hX hm h0 ho ε hε
    exact ⟨I, trigSpan_le S hI, h1⟩⟩

end IsBrownianFamily

namespace IsInt

variable [Fintype ι] [DecidableEq ι] {S : Set ι} {X : Ω → ℝ}

theorem integral_mul_eq_zero (hX : IsInt P W S X) (h : IsBrownianFamily W P) {H : Ω → ℝ}
    (hH : MemLp H 2 P) (h0 : ∀ i ∈ S, ∀ (a b : ℝ≥0) (G : Ω → ℝ), a ≤ b → b ≤ 1 →
      Measurable[past W a] G → (∃ C, ∀ ω, |G ω| ≤ C) →
        ∫ ω, H ω * (G ω * (W i b ω - W i a ω)) ∂P = 0) : ∫ ω, H ω * X ω ∂P = 0 :=
  integral_mul_eq_zero_of_approx hX.1 hH fun ε hε => by
    obtain ⟨I, hI, h1⟩ := hX.2 ε hε
    exact ⟨I, h.memLp_elemSpan hI, h1, h.integral_mul_elemSpan hH h0 hI⟩

theorem integral_eq_zero (hX : IsInt P W S X) (h : IsBrownianFamily W P) : ∫ ω, X ω ∂P = 0 := by
  have : IsProbabilityMeasure P := h.independent.isProbabilityMeasure
  have := hX.integral_mul_eq_zero h (memLp_const 1) fun i _ a b G hab _ hG _ => by
    simp_rw [one_mul]; exact h.integral_past_mul_inc hab hG
  simpa using this

theorem aestronglyMeasurable (hX : IsInt P W S X) (h : IsBrownianFamily W P) :
    AEStronglyMeasurable[past W 1] X P := by
  have hcl := isClosed_aestronglyMeasurable (F := ℝ) (p := 2) (μ := P) (h.past_le 1)
  have h1 : hX.1.toLp X ∈ closure {f : Lp ℝ 2 P | AEStronglyMeasurable[past W 1] f P} := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨I, hI, h2⟩ := hX.2 ε hε
    have hIL := h.memLp_elemSpan hI
    refine ⟨hIL.toLp I, ((h.measurable_elemSpan hI).stronglyMeasurable.aestronglyMeasurable).congr
      hIL.coeFn_toLp.symm, ?_⟩
    rw [dist_eq_norm, ← MemLp.toLp_sub, norm_toLp]
    exact h2
  rw [hcl.closure_eq] at h1
  exact AEStronglyMeasurable.congr h1 hX.1.coeFn_toLp

/-- An integral against `S` is orthogonal to every bounded elementary integral against the other
coordinates. -/
theorem orth (hX : IsInt P W S X) (h : IsBrownianFamily W P) {i : ι} (hi : i ∉ S) {a b : ℝ≥0}
    (hab : a ≤ b) {G : Ω → ℝ} (hG : Measurable[past W a] G) {C : ℝ} (hC : ∀ ω, |G ω| ≤ C) :
    ∫ ω, X ω * (G ω * (W i b ω - W i a ω)) ∂P = 0 := by
  have : IsProbabilityMeasure P := h.independent.isProbabilityMeasure
  have hL : MemLp (fun ω => G ω * (W i b ω - W i a ω)) 2 P := (h.memLp_past_mul_inc hab hG
    (memLp_of_abs_le (hG.mono (h.past_le _) le_rfl).aestronglyMeasurable hC)).1
  have := hX.integral_mul_eq_zero h hL fun j hj a' b' G' hab' _ hG' ⟨C', hC'⟩ =>
    h.elem_orth (fun hij => hi (by rw [hij]; exact hj)) hab hab' hG hG' hC hC'
  simpa [mul_comm] using this

theorem trigOrth (hX : IsInt P W S X) (h : IsBrownianFamily W P) {i : ι} (hi : i ∉ S) :
    TrigOrth P W i X := fun c φ _ _ hab _ hc =>
  hX.orth h hi hab (Real.measurable_cos.comp ((measurable_past_lin c hc).const_add φ))
    (C := 1) fun _ => Real.abs_cos_le_one _

end IsInt

end MartingalePowerUnknownTickSizesSynthesis
