/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import MartingalePowerUnknownTickSizesSynthesis.ItoChar
public import Mathlib.Analysis.Convex.Cone.Extension
public import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# A separation theorem for payoffs

On a probability space let `Q` be a subspace of `L²`, let `ℓ_u` be weights in `L²`, let `t_u` be
real numbers and let `α ≥ 0`. Suppose that `Σ s_u t_u ≤ E (Σ s_u ℓ_u - w)₊ + α E w` for all finite
sums with multipliers `s_u ≥ 0` and all `w` in `Q`. Then one function `F` with values in `[0, 1]`
almost surely satisfies `E F w = α E w` on `Q` and `E F ℓ_u ≥ t_u` for every `u` at once. The proof
is the Hahn-Banach theorem for a sublinear function.
-/

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace MartingalePowerUnknownTickSizesSynthesis

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}

/-- The mean of the positive part. -/
def pp (P : Measure Ω) (X : Ω → ℝ) : ℝ := ∫ ω, max (X ω) 0 ∂P

theorem pp_nonneg (X : Ω → ℝ) : 0 ≤ pp P X := integral_nonneg fun _ => le_max_right _ _

theorem pp_congr {X Y : Ω → ℝ} (h : X =ᵐ[P] Y) : pp P X = pp P Y :=
  integral_congr_ae (h.mono fun ω hω => by simp only [hω])

theorem pp_add_le {X Y : Ω → ℝ} (hX : Integrable X P) (hY : Integrable Y P) :
    pp P (fun ω => X ω + Y ω) ≤ pp P X + pp P Y := by
  unfold pp
  rw [← integral_add hX.pos_part hY.pos_part]
  refine integral_mono (hX.add hY).pos_part (hX.pos_part.add hY.pos_part) fun ω => ?_
  exact max_le (add_le_add (le_max_left _ _) (le_max_left _ _))
    (add_nonneg (le_max_right _ _) (le_max_right _ _))

theorem pp_smul {a : ℝ} (ha : 0 ≤ a) (X : Ω → ℝ) : pp P (fun ω => a * X ω) = a * pp P X := by
  unfold pp
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  simp only
  rw [mul_max_of_nonneg _ _ ha, mul_zero]

theorem pp_mono {X Y : Ω → ℝ} (hX : Integrable X P) (hY : Integrable Y P) (h : X ≤ᵐ[P] Y) :
    pp P X ≤ pp P Y :=
  integral_mono_ae hX.pos_part hY.pos_part (h.mono fun _ hω => max_le_max hω le_rfl)

theorem integral_le_pp {X : Ω → ℝ} (hX : Integrable X P) : ∫ ω, X ω ∂P ≤ pp P X :=
  integral_mono hX hX.pos_part fun _ => le_max_left _ _

theorem lp_integrable [IsProbabilityMeasure P] (X : Lp ℝ 2 P) : Integrable X P :=
  (Lp.memLp X).integrable (by norm_num)

theorem separation [IsProbabilityMeasure P] {α : ℝ} (hα0 : 0 ≤ α) (Q : Submodule ℝ (Lp ℝ 2 P))
    {U : Type*} (ℓ : U → Lp ℝ 2 P) (t : U → ℝ)
    (hbd : ∀ (s : U →₀ ℝ≥0) (w : Lp ℝ 2 P), w ∈ Q →
      (s.sum fun u a => (a : ℝ) * t u) ≤
        pp P (((s.sum fun u a => (a : ℝ) • ℓ u) - w : Lp ℝ 2 P)) + α * ∫ ω, w ω ∂P) :
    ∃ F : Lp ℝ 2 P, (∀ᵐ ω ∂P, 0 ≤ F ω ∧ F ω ≤ 1) ∧
      (∀ w ∈ Q, ∫ ω, F ω * w ω ∂P = α * ∫ ω, w ω ∂P) ∧ ∀ u, t u ≤ ∫ ω, F ω * ℓ u ω ∂P := by
  classical
  set LL : (U →₀ ℝ≥0) → Lp ℝ 2 P := fun s => s.sum fun u a => (a : ℝ) • ℓ u with hLL
  set TT : (U →₀ ℝ≥0) → ℝ := fun s => s.sum fun u a => (a : ℝ) * t u with hTT
  have LL_add : ∀ s s', LL (s + s') = LL s + LL s' := fun s s' =>
    Finsupp.sum_add_index' (by simp) fun u a b => by push_cast; rw [add_smul]
  have TT_add : ∀ s s', TT (s + s') = TT s + TT s' := fun s s' =>
    Finsupp.sum_add_index' (by simp) fun u a b => by push_cast; ring
  have LL_smul : ∀ (a : ℝ≥0) s, LL (a • s) = (a : ℝ) • LL s := fun a s => by
    simp only [hLL]
    rw [Finsupp.sum_smul_index (by simp), Finsupp.smul_sum]
    refine Finsupp.sum_congr fun u _ => ?_
    simp [mul_smul]
  have TT_smul : ∀ (a : ℝ≥0) s, TT (a • s) = (a : ℝ) * TT s := fun a s => by
    simp only [hTT]
    rw [Finsupp.sum_smul_index (by simp), Finsupp.mul_sum]
    refine Finsupp.sum_congr fun u _ => ?_
    simp [mul_assoc]
  -- the values over which the sublinear function is an infimum
  let val : Lp ℝ 2 P → (U →₀ ℝ≥0) → Lp ℝ 2 P → ℝ := fun X s w =>
    pp P ((X + LL s - w : Lp ℝ 2 P)) + α * ∫ ω, w ω ∂P - TT s
  let N : Lp ℝ 2 P → ℝ := fun X => sInf {r | ∃ s, ∃ w ∈ Q, r = val X s w}
  have hne : ∀ X, {r | ∃ s, ∃ w ∈ Q, r = val X s w}.Nonempty := fun X =>
    ⟨_, 0, 0, Q.zero_mem, rfl⟩
  have hbelow : ∀ X, BddBelow {r | ∃ s, ∃ w ∈ Q, r = val X s w} := by
    intro X
    refine ⟨-pp P ((-X : Lp ℝ 2 P)), ?_⟩
    rintro r ⟨s, w, hw, rfl⟩
    have h1 := hbd s w hw
    have h2 : pp P ((LL s - w : Lp ℝ 2 P)) ≤ pp P ((X + LL s - w : Lp ℝ 2 P)) +
        pp P ((-X : Lp ℝ 2 P)) := by
      refine le_trans (le_of_eq (pp_congr ?_)) (pp_add_le (lp_integrable _) (lp_integrable _))
      have : LL s - w = (X + LL s - w) + -X := by abel
      conv_lhs => rw [this]
      exact Lp.coeFn_add _ _
    simp only [val]
    linarith
  have hNle : ∀ X s w, w ∈ Q → N X ≤ val X s w := fun X s w hw =>
    csInf_le (hbelow X) ⟨s, w, hw, rfl⟩
  have hNge : ∀ X r, (∀ s w, w ∈ Q → r ≤ val X s w) → r ≤ N X := fun X r hr =>
    le_csInf (hne X) (by rintro _ ⟨s, w, hw, rfl⟩; exact hr s w hw)
  have int_add : ∀ v w : Lp ℝ 2 P, ∫ ω, (v + w : Lp ℝ 2 P) ω ∂P = ∫ ω, v ω ∂P + ∫ ω, w ω ∂P :=
    fun v w => by
      rw [integral_congr_ae (Lp.coeFn_add v w)]
      exact integral_add (lp_integrable v) (lp_integrable w)
  have int_smul : ∀ (a : ℝ) (w : Lp ℝ 2 P), ∫ ω, (a • w : Lp ℝ 2 P) ω ∂P = a * ∫ ω, w ω ∂P :=
    fun a w => by
      rw [integral_congr_ae (Lp.coeFn_smul a w)]
      exact integral_const_mul _ _
  have pp_smul' : ∀ {a : ℝ}, 0 ≤ a → ∀ w : Lp ℝ 2 P, pp P ((a • w : Lp ℝ 2 P)) = a * pp P w :=
    fun ha w => by rw [pp_congr (Lp.coeFn_smul _ w)]; exact pp_smul ha _
  have hom1 : ∀ a : ℝ, 0 < a → ∀ X, N (a • X) ≤ a * N X := by
    intro a ha X
    rw [← div_le_iff₀' ha]
    refine hNge X _ fun s w hw => ?_
    rw [div_le_iff₀' ha]
    set a' : ℝ≥0 := ⟨a, ha.le⟩ with ha'
    refine (hNle (a • X) (a' • s) (a • w) (Q.smul_mem a hw)).trans (le_of_eq ?_)
    have e : a • X + LL (a' • s) - a • w = a • (X + LL s - w) := by
      rw [LL_smul, smul_sub, smul_add]; rfl
    simp only [val]
    rw [e, pp_smul' ha.le, int_smul, TT_smul]
    rw [show ((a' : ℝ≥0) : ℝ) = a from rfl]; ring
  obtain ⟨g, -, hg⟩ := exists_extension_of_le_sublinear (E := Lp ℝ 2 P) ⟨⊥, 0⟩ N
    (fun a ha X => by
      refine le_antisymm (hom1 a ha X) ?_
      have h1 := hom1 a⁻¹ (inv_pos.2 ha) (a • X)
      rw [smul_smul, inv_mul_cancel₀ ha.ne', one_smul] at h1
      calc a * N X ≤ a * (a⁻¹ * N (a • X)) := mul_le_mul_of_nonneg_left h1 ha.le
        _ = N (a • X) := by field_simp)
    (fun X Y => by
      have h1 : ∀ s w, w ∈ Q → N (X + Y) - val X s w ≤ N Y := fun s w hw =>
        hNge Y _ fun s' w' hw' => by
          rw [sub_le_iff_le_add']
          refine (hNle (X + Y) (s + s') (w + w') (Q.add_mem hw hw')).trans ?_
          have e : X + Y + LL (s + s') - (w + w') = (X + LL s - w) + (Y + LL s' - w') := by
            rw [LL_add]; abel
          simp only [val]
          rw [e, int_add, TT_add]
          have h2 : pp P (((X + LL s - w) + (Y + LL s' - w') : Lp ℝ 2 P)) ≤ _ :=
            le_trans (le_of_eq (pp_congr (Lp.coeFn_add _ _)))
              (pp_add_le (lp_integrable (X + LL s - w)) (lp_integrable (Y + LL s' - w')))
          linarith
      have h2 : N (X + Y) - N Y ≤ N X := hNge X _ fun s w hw => by linarith [h1 s w hw]
      linarith)
    (fun x => by
      have hx : (x : Lp ℝ 2 P) = 0 := by
        exact (Submodule.mem_bot ℝ).1 x.2
      have h1 : (0 : ℝ) ≤ N x := hNge _ _ fun s w hw => by
        have h2 := hbd s w hw
        simp only [val]
        rw [hx, zero_add]
        linarith
      exact h1)
  have val0 : ∀ X s w, X + LL s - w = 0 → val X s w = α * ∫ ω, w ω ∂P - TT s := fun X s w h => by
    simp only [val]
    rw [h, pp_congr (Lp.coeFn_zero ℝ 2 P)]
    simp [pp]
  have LL0 : LL 0 = 0 := by simp [hLL]
  have TT0 : TT 0 = 0 := by simp [hTT]
  have int0 : ∫ ω, (0 : Lp ℝ 2 P) ω ∂P = 0 := by
    rw [integral_congr_ae (Lp.coeFn_zero ℝ 2 P)]; simp
  have gpp : ∀ X, g X ≤ pp P X := fun X => by
    refine (hg X).trans ((hNle X 0 0 Q.zero_mem).trans (le_of_eq ?_))
    simp only [val]
    rw [LL0, TT0, int0, add_zero, sub_zero, sub_zero]; ring
  have gw : ∀ w ∈ Q, g w ≤ α * ∫ ω, w ω ∂P := fun w hw => by
    refine (hg w).trans ((hNle w 0 w hw).trans (le_of_eq ?_))
    rw [val0 _ _ _ (by rw [LL0]; abel), TT0, sub_zero]
  have gb : ∀ X, ‖g X‖ ≤ 1 * ‖X‖ := by
    have h1 : ∀ X, g X ≤ ‖X‖ := fun X => by
      refine (gpp X).trans ?_
      rw [← nrm_coe]
      refine le_trans ?_ (integral_abs_le_nrm (Lp.memLp X))
      exact integral_mono (lp_integrable X).pos_part (lp_integrable X).abs fun ω =>
        max_le (le_abs_self _) (abs_nonneg _)
    intro X
    rw [one_mul, Real.norm_eq_abs, abs_le]
    refine ⟨?_, h1 X⟩
    have h2 := h1 (-X)
    rw [map_neg, norm_neg] at h2; linarith
  set F : Lp ℝ 2 P := (InnerProductSpace.toDual ℝ (Lp ℝ 2 P)).symm (g.mkContinuous 1 gb) with hF
  have hFg : ∀ X : Lp ℝ 2 P, ∫ ω, F ω * X ω ∂P = g X := fun X => by
    have h1 : inner ℝ F X = g X := by
      rw [hF, InnerProductSpace.toDual_symm_apply]; rfl
    rw [← h1, inner_eq]
    simp_rw [mul_comm]
  have hind : ∀ (E : Set Ω) (hE : MeasurableSet E), ∫ ω in E, F ω ∂P =
      g (indicatorConstLp 2 hE (measure_ne_top P E) (1 : ℝ)) := by
    intro E hE
    rw [← hFg, ← integral_indicator hE]
    refine integral_congr_ae ?_
    filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := hE) (hμs := measure_ne_top P E)
      (c := (1 : ℝ))] with ω h1
    rw [h1]
    by_cases h2 : ω ∈ E <;> simp [h2]
  refine ⟨F, ?_, fun w hw => ?_, fun u => ?_⟩
  · have h1 : 0 ≤ᵐ[P] F := by
      refine ae_nonneg_of_forall_setIntegral_nonneg (lp_integrable F) fun E hE _ => ?_
      rw [hind E hE]
      have h2 := gpp (-(indicatorConstLp 2 hE (measure_ne_top P E) (1 : ℝ)))
      rw [map_neg] at h2
      have h3 : pp P ((-(indicatorConstLp 2 hE (measure_ne_top P E) (1 : ℝ)) : Lp ℝ 2 P)) = 0 := by
        have : pp P ((-(indicatorConstLp 2 hE (measure_ne_top P E) (1 : ℝ)) : Lp ℝ 2 P)) =
            pp P fun _ => 0 := by
          unfold pp
          refine integral_congr_ae ?_
          filter_upwards [Lp.coeFn_neg (indicatorConstLp 2 hE (measure_ne_top P E) (1 : ℝ)),
            indicatorConstLp_coeFn (p := 2) (hs := hE) (hμs := measure_ne_top P E)
              (c := (1 : ℝ))] with ω h4 h5
          rw [h4, Pi.neg_apply, h5]
          by_cases h2 : ω ∈ E <;> simp [h2]
        rw [this]; simp [pp]
      linarith
    have h2 : F ≤ᵐ[P] fun _ => (1 : ℝ) := by
      refine ae_le_of_forall_setIntegral_le (lp_integrable F) (integrable_const _) fun E hE _ => ?_
      rw [hind E hE]
      refine (gpp _).trans (le_of_eq ?_)
      rw [← integral_indicator hE]
      unfold pp
      refine integral_congr_ae ?_
      filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := hE) (hμs := measure_ne_top P E)
        (c := (1 : ℝ))] with ω h5
      rw [h5]
      by_cases h2 : ω ∈ E <;> simp [h2]
    filter_upwards [h1, h2] with ω h3 h4 using ⟨h3, h4⟩
  · rw [hFg]
    refine le_antisymm (gw w hw) ?_
    have h1 := gw (-w) (Q.neg_mem hw)
    have h2 : ∫ ω, (-w : Lp ℝ 2 P) ω ∂P = -∫ ω, w ω ∂P := by
      rw [integral_congr_ae (Lp.coeFn_neg w)]; exact integral_neg _
    rw [map_neg, h2] at h1; linarith
  · rw [hFg]
    have h1 := (hg (-ℓ u)).trans (hNle (-ℓ u) (Finsupp.single u 1) 0 Q.zero_mem)
    have h2 : LL (Finsupp.single u 1) = ℓ u := by simp [hLL]
    have h3 : TT (Finsupp.single u 1) = t u := by simp [hTT]
    rw [val0 _ _ _ (by rw [h2]; abel), h3, int0, map_neg] at h1
    linarith

end MartingalePowerUnknownTickSizesSynthesis
