/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import MartingalePowerUnknownTickSizesSynthesis.Separation

/-!
# Payoffs of the Brownian problem

The feasible set `𝒞_c` consists of the functions of the two paths with values in `[0, 1]` and mean
`c` that are orthogonal to the elementary integrals against `A`. The separation theorem produces
payoffs that meet several lower bounds at once.
-/

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace MartingalePowerUnknownTickSizesSynthesis

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

section General

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {ι : Type*} {W : ι → ℝ≥0 → Ω → ℝ}
  [Fintype ι] [DecidableEq ι] {S : Set ι}

theorem IsInt.zero : IsInt P W S fun _ => 0 :=
  ⟨MemLp.zero', fun ε hε => ⟨0, Submodule.zero_mem _, by simpa [nrm] using hε⟩⟩

theorem IsInt.add (h : IsBrownianFamily W P) {X Y : Ω → ℝ} (hX : IsInt P W S X)
    (hY : IsInt P W S Y) : IsInt P W S fun ω => X ω + Y ω := by
  refine ⟨hX.1.add hY.1, fun ε hε => ?_⟩
  obtain ⟨I, hI, h1⟩ := hX.2 (ε / 2) (by linarith)
  obtain ⟨J, hJ, h2⟩ := hY.2 (ε / 2) (by linarith)
  refine ⟨I + J, Submodule.add_mem _ hI hJ, ?_⟩
  have h3 := nrm_add_le (P := P) (hX.1.sub (h.memLp_elemSpan hI)) (hY.1.sub (h.memLp_elemSpan hJ))
  have e : (fun ω => X ω + Y ω - (I + J) ω) = fun ω => (X - I) ω + (Y - J) ω := by
    ext ω; simp only [Pi.add_apply, Pi.sub_apply]; ring
  rw [e]
  calc _ ≤ _ := h3
    _ < ε / 2 + ε / 2 := add_lt_add h1 h2
    _ = ε := by ring

theorem IsInt.smul {X : Ω → ℝ} (hX : IsInt P W S X) (a : ℝ) : IsInt P W S fun ω => a * X ω := by
  refine ⟨hX.1.const_mul a, fun ε hε => ?_⟩
  obtain ⟨I, hI, h1⟩ := hX.2 (ε / (|a| + 1)) (by positivity)
  refine ⟨a • I, Submodule.smul_mem _ a hI, ?_⟩
  have e : (fun ω => a * X ω - (a • I) ω) = fun ω => a * (X ω - I ω) := by
    ext ω; simp only [Pi.smul_apply, smul_eq_mul]; ring
  rw [e, nrm_const_mul]
  calc |a| * nrm P (fun ω => X ω - I ω) ≤ (|a| + 1) * nrm P (fun ω => X ω - I ω) := by
        gcongr
        · exact nrm_nonneg _
        · linarith
    _ < (|a| + 1) * (ε / (|a| + 1)) := by gcongr
    _ = ε := by field_simp

theorem IsInt.congr {X Y : Ω → ℝ} (hX : IsInt P W S X) (h : X =ᵐ[P] Y) : IsInt P W S Y := by
  refine ⟨hX.1.ae_eq h, fun ε hε => ?_⟩
  obtain ⟨I, hI, h1⟩ := hX.2 ε hε
  exact ⟨I, hI, by
    rwa [← nrm_congr (f := fun ω => X ω - I ω) (h.mono fun ω hω => by simp only [hω])]⟩

end General

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {D : ℕ} {B A : Fin D → ℝ≥0 → Ω → ℝ}

theorem elementaryIntegrals_inl : elementaryIntegrals (Sum.elim B A) B =
    elemSpan (Sum.elim B A) (Set.range Sum.inl) := by
  refine congrArg _ (Set.ext fun I => ⟨?_, ?_⟩)
  · rintro ⟨i, s, t, G, hst, ht, hG, hC, rfl⟩
    exact ⟨Sum.inl i, s, t, G, ⟨i, rfl⟩, hst, ht, hG, hC, rfl⟩
  · rintro ⟨_, s, t, G, ⟨i, rfl⟩, hst, ht, hG, hC, rfl⟩
    exact ⟨i, s, t, G, hst, ht, hG, hC, rfl⟩

theorem elementaryIntegrals_inr : elementaryIntegrals (Sum.elim B A) A =
    elemSpan (Sum.elim B A) (Set.range Sum.inr) := by
  refine congrArg _ (Set.ext fun I => ⟨?_, ?_⟩)
  · rintro ⟨i, s, t, G, hst, ht, hG, hC, rfl⟩
    exact ⟨Sum.inr i, s, t, G, ⟨i, rfl⟩, hst, ht, hG, hC, rfl⟩
  · rintro ⟨_, s, t, G, ⟨i, rfl⟩, hst, ht, hG, hC, rfl⟩
    exact ⟨i, s, t, G, hst, ht, hG, hC, rfl⟩

theorem approx_iff {V : Submodule ℝ (Ω → ℝ)} {X : Ω → ℝ} :
    (∀ ε > 0, ∃ I ∈ V, ∫ ω, (X ω - I ω) ^ 2 ∂P < ε) ↔
      ∀ ε > 0, ∃ I ∈ V, nrm P (fun ω => X ω - I ω) < ε := by
  constructor
  · intro h ε hε
    obtain ⟨I, hI, h1⟩ := h (ε ^ 2) (by positivity)
    exact ⟨I, hI, by rw [nrm, Real.sqrt_lt' hε]; exact h1⟩
  · intro h ε hε
    obtain ⟨I, hI, h1⟩ := h (√ε) (Real.sqrt_pos.2 hε)
    refine ⟨I, hI, ?_⟩
    rw [← nrm_sq, ← Real.sq_sqrt hε.le]
    exact pow_lt_pow_left₀ h1 (nrm_nonneg _) (by norm_num)

theorem isIto_iff_B {X : Ω → ℝ} : IsItoIntegral P (Sum.elim B A) B X ↔
    IsInt P (Sum.elim B A) (Set.range Sum.inl) X := by
  rw [IsItoIntegral, IsInt, elementaryIntegrals_inl, approx_iff]

theorem isIto_iff_A {X : Ω → ℝ} : IsItoIntegral P (Sum.elim B A) A X ↔
    IsInt P (Sum.elim B A) (Set.range Sum.inr) X := by
  rw [IsItoIntegral, IsInt, elementaryIntegrals_inr, approx_iff]

theorem trigOrth_const (h : IsBrownianFamily (Sum.elim B A) P) (c : ℝ) (i : Fin D ⊕ Fin D) :
    TrigOrth P (Sum.elim B A) i fun _ => c := by
  intro d φ a b hab _ hd
  rw [integral_const_mul, h.integral_past_mul_inc hab (measurable_past_cos φ hd), mul_zero]

theorem TrigOrth.sub (h : IsBrownianFamily (Sum.elim B A) P) {i : Fin D ⊕ Fin D} {X Y : Ω → ℝ}
    (hX2 : MemLp X 2 P) (hY2 : MemLp Y 2 P) (hX : TrigOrth P (Sum.elim B A) i X)
    (hY : TrigOrth P (Sum.elim B A) i Y) : TrigOrth P (Sum.elim B A) i fun ω => X ω - Y ω := by
  intro d φ a b hab hb hd
  simp_rw [sub_mul]
  rw [integral_sub (integrable_mul' hX2 (h.memLp_trig d φ i a b))
    (integrable_mul' hY2 (h.memLp_trig d φ i a b)), hX d φ a b hab hb hd, hY d φ a b hab hb hd,
    sub_zero]

theorem memLp_of_unit [IsFiniteMeasure P] {F : Ω → ℝ} (hm : AEStronglyMeasurable F P)
    (h01 : ∀ᵐ ω ∂P, 0 ≤ F ω ∧ F ω ≤ 1) {p : ℝ≥0∞} : MemLp F p P :=
  MemLp.of_bound hm 1 (h01.mono fun ω hω => by
    rw [Real.norm_eq_abs, abs_of_nonneg hω.1]; exact hω.2)

/-- The feasible set in terms of orthogonality. -/
theorem payoff_iff (h : IsBrownianFamily (Sum.elim B A) P) {c : ℝ} {F : Ω → ℝ} :
    IsBrownianPayoff P B A c F ↔ (∀ᵐ ω ∂P, 0 ≤ F ω ∧ F ω ≤ 1) ∧
      AEStronglyMeasurable[past (Sum.elim B A) 1] F P ∧ ∫ ω, F ω ∂P = c ∧
      ∀ i : Fin D, TrigOrth P (Sum.elim B A) (Sum.inr i) F := by
  have : IsProbabilityMeasure P := h.independent.isProbabilityMeasure
  rw [IsBrownianPayoff, isIto_iff_B]
  refine and_congr_right fun h01 => ⟨fun hI => ?_, fun ⟨hm, hc, ho⟩ => ?_⟩
  · have hm := (hI.aestronglyMeasurable h).add
      (aesm_past_const 1 c)
    have hF2 : MemLp F 2 P := by
      have := hI.1.add (memLp_const c)
      exact this.ae_eq (Eventually.of_forall fun ω => by simp)
    refine ⟨hm.congr (Eventually.of_forall fun ω => by simp), ?_, fun i => ?_⟩
    · have h1 := hI.integral_eq_zero h
      rw [integral_sub (hF2.integrable (by norm_num)) (integrable_const _)] at h1
      simp only [integral_const, probReal_univ, one_smul] at h1
      linarith
    · have h1 := (hI.trigOrth h (i := Sum.inr i) (by simp)).sub h hI.1 (memLp_const (-c))
        (trigOrth_const h (-c) _)
      simpa using h1
  · have hF2 : MemLp F 2 P := memLp_of_unit (hm.mono (h.past_le 1)) h01
    refine h.isInt_of_orth _ (hF2.sub (memLp_const c))
      (hm.sub (aesm_past_const 1 c)) ?_ ?_
    · rw [integral_sub (hF2.integrable (by norm_num)) (integrable_const _), hc]
      simp
    · rintro (i | i) hi
      · exact absurd ⟨i, rfl⟩ hi
      · exact (ho i).sub h hF2 (memLp_const c) (trigOrth_const h c _)

theorem IsBrownianPayoff.memLp (h : IsBrownianFamily (Sum.elim B A) P) {c : ℝ} {F : Ω → ℝ}
    (hF : IsBrownianPayoff P B A c F) {p : ℝ≥0∞} : MemLp F p P := by
  have : IsProbabilityMeasure P := h.independent.isProbabilityMeasure
  exact memLp_of_unit (((payoff_iff h).1 hF).2.1.mono (h.past_le 1)) hF.1

/-- A payoff is orthogonal to every integral against `A`. -/
theorem IsBrownianPayoff.integral_mul_A (h : IsBrownianFamily (Sum.elim B A) P) {c : ℝ}
    {F G : Ω → ℝ} (hF : IsBrownianPayoff P B A c F)
    (hG : IsInt P (Sum.elim B A) (Set.range Sum.inr) G) : ∫ ω, F ω * G ω ∂P = 0 := by
  have : IsProbabilityMeasure P := h.independent.isProbabilityMeasure
  refine hG.integral_mul_eq_zero h (hF.memLp h) fun i hi a b G hab _ hG ⟨C, hC⟩ => ?_
  obtain ⟨j, rfl⟩ := hi
  have h1 := (isIto_iff_B.1 hF.2).orth h (i := Sum.inr j) (by simp) hab hG hC
  have h2 : ∫ ω, c * (G ω * ((Sum.elim B A) (Sum.inr j) b ω - (Sum.elim B A) (Sum.inr j) a ω)) ∂P
      = 0 := by rw [integral_const_mul, h.integral_past_mul_inc hab hG, mul_zero]
  have hL : MemLp (fun ω => G ω *
      ((Sum.elim B A) (Sum.inr j) b ω - (Sum.elim B A) (Sum.inr j) a ω)) 2 P :=
    (h.memLp_past_mul_inc hab hG
      (memLp_of_abs_le (hG.mono (h.past_le _) le_rfl).aestronglyMeasurable hC)).1
  simp_rw [sub_mul] at h1
  rw [integral_sub (integrable_mul' (hF.memLp h) hL) (hL.const_mul c |>.integrable (by norm_num)),
    h2, sub_zero] at h1
  exact h1

/-- Many lower bounds are met by one payoff as soon as no nonnegative combination violates the dual
bound. -/
theorem exists_payoff (h : IsBrownianFamily (Sum.elim B A) P) {α : ℝ} (hα : 0 ≤ α)
    {U : Type*} (ℓ : U → Ω → ℝ) (t : U → ℝ) (hℓ : ∀ u, MemLp (ℓ u) 2 P)
    (hm : ∀ u, AEStronglyMeasurable[past (Sum.elim B A) 1] (ℓ u) P)
    (hbd : ∀ (s : U →₀ ℝ≥0) (q : ℝ) (G : Ω → ℝ), IsInt P (Sum.elim B A) (Set.range Sum.inr) G →
      (s.sum fun u a => (a : ℝ) * t u) ≤
        pp P (fun ω => (s.sum fun u a => (a : ℝ) * ℓ u ω) - q - G ω) + α * q) :
    ∃ F, IsBrownianPayoff P B A α F ∧ ∀ u, t u ≤ ∫ ω, F ω * ℓ u ω ∂P := by
  have : IsProbabilityMeasure P := h.independent.isProbabilityMeasure
  let Q : Submodule ℝ (Lp ℝ 2 P) :=
    { carrier := {w | ∃ (q : ℝ) (G : Ω → ℝ), IsInt P (Sum.elim B A) (Set.range Sum.inr) G ∧
        w =ᵐ[P] fun ω => q + G ω}
      add_mem' := by
        rintro v w ⟨q, G, hG, hv⟩ ⟨q', G', hG', hw⟩
        refine ⟨q + q', _, hG.add h hG', ?_⟩
        filter_upwards [Lp.coeFn_add v w, hv, hw] with ω h1 h2 h3
        rw [h1, Pi.add_apply, h2, h3]; ring
      zero_mem' := ⟨0, _, IsInt.zero, by
        filter_upwards [Lp.coeFn_zero ℝ 2 P] with ω h1
        rw [h1]; simp⟩
      smul_mem' := by
        rintro a w ⟨q, G, hG, hw⟩
        refine ⟨a * q, _, hG.smul a, ?_⟩
        filter_upwards [Lp.coeFn_smul a w, hw] with ω h1 h2
        rw [h1, Pi.smul_apply, h2, smul_eq_mul]; ring }
  have hsum : ∀ s : U →₀ ℝ≥0, (s.sum fun u a => (a : ℝ) • (hℓ u).toLp (ℓ u) : Lp ℝ 2 P) =ᵐ[P]
      fun ω => s.sum fun u a => (a : ℝ) * ℓ u ω := by
    intro s
    simp only [Finsupp.sum]
    refine (Lp.coeFn_finsetSum _ _).trans ?_
    have h1 : ∀ᵐ ω ∂P, ∀ u ∈ s.support,
        (((s u : ℝ≥0) : ℝ) • (hℓ u).toLp (ℓ u) : Lp ℝ 2 P) ω = (s u : ℝ) * ℓ u ω := by
      refine (ae_ball_iff (S := (s.support : Set U)) s.support.countable_toSet).2 fun u _ => ?_
      filter_upwards [Lp.coeFn_smul ((s u : ℝ≥0) : ℝ) ((hℓ u).toLp (ℓ u)),
        (hℓ u).coeFn_toLp] with ω h2 h3
      rw [h2, Pi.smul_apply, h3, smul_eq_mul]
    filter_upwards [h1] with ω h2
    rw [Finset.sum_apply]
    exact Finset.sum_congr rfl h2
  obtain ⟨F, h01, hQ, hF⟩ := separation (P := P) hα Q (fun u => (hℓ u).toLp (ℓ u)) t (by
    rintro s w ⟨q, G, hG, hw⟩
    have h1 : pp P (((s.sum fun u a => (a : ℝ) • (hℓ u).toLp (ℓ u)) - w : Lp ℝ 2 P)) =
        pp P (fun ω => (s.sum fun u a => (a : ℝ) * ℓ u ω) - q - G ω) := by
      refine pp_congr ?_
      filter_upwards [Lp.coeFn_sub (s.sum fun u a => (a : ℝ) • (hℓ u).toLp (ℓ u)) w, hsum s,
        hw] with ω h1 h2 h3
      rw [h1, Pi.sub_apply, h2, h3]; ring
    have h2 : ∫ ω, w ω ∂P = q := by
      rw [integral_congr_ae hw, integral_add (integrable_const _) (hG.1.integrable (by norm_num)),
        hG.integral_eq_zero h]
      simp
    rw [h1, h2]
    exact hbd s q G hG)
  -- project on the past up to time one
  have hle := h.past_le 1
  set F' := P[F | past (Sum.elim B A) 1] with hF'
  have hFi := lp_integrable F
  have hpull : ∀ X : Ω → ℝ, MemLp X 2 P → AEStronglyMeasurable[past (Sum.elim B A) 1] X P →
      ∫ ω, F' ω * X ω ∂P = ∫ ω, F ω * X ω ∂P := by
    intro X hX hXm
    have h1 := condExp_mul_of_aestronglyMeasurable_right hXm (integrable_mul' (Lp.memLp F) hX) hFi
    have h2 := integral_condExp (μ := P) (f := fun ω => F ω * X ω) hle
    rw [← h2]
    exact integral_congr_ae (h1.symm.trans (by rfl))
  refine ⟨F', (payoff_iff h).2 ⟨?_, stronglyMeasurable_condExp.aestronglyMeasurable, ?_, ?_⟩, ?_⟩
  · have h1 : 0 ≤ᵐ[P] F' := condExp_nonneg (h01.mono fun ω hω => hω.1)
    have h2 : F' ≤ᵐ[P] P[fun _ => (1 : ℝ) | past (Sum.elim B A) 1] :=
      condExp_mono hFi (integrable_const _) (h01.mono fun ω hω => hω.2)
    rw [condExp_const hle] at h2
    filter_upwards [h1, h2] with ω h3 h4 using ⟨h3, h4⟩
  · rw [hF', integral_condExp hle]
    have hone : MemLp (fun _ : Ω => (1 : ℝ)) 2 P := memLp_const 1
    have h1 := hQ (hone.toLp _) ⟨1, _, IsInt.zero, hone.coeFn_toLp.mono fun ω hω => by
      rw [hω]; simp⟩
    have h2 : ∫ ω, F ω * hone.toLp (fun _ => (1 : ℝ)) ω ∂P = ∫ ω, F ω ∂P :=
      integral_congr_ae (hone.coeFn_toLp.mono fun ω hω => by simp only [hω, mul_one])
    have h3 : ∫ ω, hone.toLp (fun _ => (1 : ℝ)) ω ∂P = 1 := by
      rw [integral_congr_ae hone.coeFn_toLp]; simp
    rw [h2, h3, mul_one] at h1; exact h1
  · intro i c φ a b hab hb hc
    have hL := h.memLp_trig c φ (Sum.inr i) a b
    have hLm : Measurable[past (Sum.elim B A) 1] fun ω => Real.cos (φ + lin (Sum.elim B A) c ω) *
        ((Sum.elim B A) (Sum.inr i) b ω - (Sum.elim B A) (Sum.inr i) a ω) :=
      (Real.measurable_cos.comp ((measurable_past_lin c
        fun x hx => (hc x hx).trans (hab.trans hb)).const_add φ)).mul
        ((measurable_past _ hb).sub (measurable_past _ (hab.trans hb)))
    rw [hpull _ hL hLm.stronglyMeasurable.aestronglyMeasurable]
    have hI : IsInt P (Sum.elim B A) (Set.range Sum.inr) fun ω =>
        Real.cos (φ + lin (Sum.elim B A) c ω) *
        ((Sum.elim B A) (Sum.inr i) b ω - (Sum.elim B A) (Sum.inr i) a ω) :=
      ⟨hL, fun ε hε => ⟨_, trigSpan_le _ (Submodule.subset_span
        ⟨c, φ, Sum.inr i, a, b, ⟨i, rfl⟩, hab, hb, hc, rfl⟩), by simpa [nrm] using hε⟩⟩
    have h1 := hQ (hL.toLp _) ⟨0, _, hI, hL.coeFn_toLp.mono fun ω hω => by
      rw [hω]; exact (zero_add _).symm⟩
    rw [integral_congr_ae hL.coeFn_toLp, hI.integral_eq_zero h, mul_zero] at h1
    rw [← h1]
    exact integral_congr_ae (hL.coeFn_toLp.mono fun ω hω => by simp only [hω])
  · intro u
    rw [hpull _ (hℓ u) (hm u)]
    refine (hF u).trans (le_of_eq ?_)
    exact integral_congr_ae ((hℓ u).coeFn_toLp.mono fun ω hω => by simp only [hω])

end MartingalePowerUnknownTickSizesSynthesis
