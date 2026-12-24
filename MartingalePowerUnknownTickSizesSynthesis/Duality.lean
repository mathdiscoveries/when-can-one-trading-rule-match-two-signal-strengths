/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module


public import MartingalePowerUnknownTickSizesSynthesis.Weights

/-!
# Duality, attainment and the minimax form of the loss
-/

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace MartingalePowerUnknownTickSizesSynthesis

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {D : ℕ} {B A : Fin D → ℝ≥0 → Ω → ℝ}

/-- `G` is an integral against the coordinates of `A`. -/
abbrev AInt (P : Measure Ω) (B A : Fin D → ℝ≥0 → Ω → ℝ) (G : Ω → ℝ) : Prop :=
  IsInt P (Sum.elim B A) (Set.range Sum.inr) G

/-- Weak duality. -/
theorem weak_duality (h : IsBrownianFamily (Sum.elim B A) P) {α : ℝ} {F ℓ G : Ω → ℝ} (q : ℝ)
    (hF : IsBrownianPayoff P B A α F) (hℓ : MemLp ℓ 2 P) (hG : AInt P B A G) :
    ∫ ω, F ω * ℓ ω ∂P ≤ pp P (fun ω => ℓ ω - q - G ω) + α * q := by
  have : IsProbabilityMeasure P := h.independent.isProbabilityMeasure
  have hF2 : MemLp F 2 P := hF.memLp h
  have h1 : ∫ ω, F ω ∂P = α := ((payoff_iff h).1 hF).2.2.1
  have h2 : ∫ ω, F ω * G ω ∂P = 0 := hF.integral_mul_A h hG
  have hi1 := integrable_mul' hF2 hℓ
  have hi2 : Integrable (fun ω => F ω * q) P := (hF2.integrable (by norm_num)).mul_const q
  have hi3 := integrable_mul' hF2 hG.1
  have hX : MemLp (fun ω => ℓ ω - q - G ω) 2 P := (hℓ.sub (memLp_const q)).sub hG.1
  have hi4 : Integrable (fun ω => ℓ ω - q - G ω) P := hX.integrable (by norm_num)
  have h3 : ∫ ω, F ω * (ℓ ω - q - G ω) ∂P ≤ pp P (fun ω => ℓ ω - q - G ω) := by
    refine integral_mono_ae (integrable_mul' hF2 hX) hi4.pos_part (hF.1.mono fun ω hω => ?_)
    calc F ω * (ℓ ω - q - G ω) ≤ F ω * max (ℓ ω - q - G ω) 0 :=
          mul_le_mul_of_nonneg_left (le_max_left _ _) hω.1
      _ ≤ 1 * max (ℓ ω - q - G ω) 0 := mul_le_mul_of_nonneg_right hω.2 (le_max_right _ _)
      _ = _ := one_mul _
  have h4 : ∫ ω, F ω * (ℓ ω - q - G ω) ∂P = ∫ ω, F ω * ℓ ω ∂P - α * q := by
    have e : (fun ω => F ω * (ℓ ω - q - G ω)) = fun ω => (F ω * ℓ ω - F ω * q) - F ω * G ω := by
      ext ω; ring
    have hi5 : Integrable (fun ω => F ω * ℓ ω - F ω * q) P := hi1.sub hi2
    rw [e, integral_sub hi5 hi3, integral_sub hi1 hi2, integral_mul_const, h1, h2, sub_zero]
  linarith

/-- One payoff meets a family of lower bounds as soon as every average of them respects the dual
bound. -/
theorem exists_payoff_avg (h : IsBrownianFamily (Sum.elim B A) P) {α : ℝ} (hα : 0 ≤ α)
    (hα1 : α ≤ 1) {U : Type*} (ℓ : U → Ω → ℝ) (t : U → ℝ) (hℓ : ∀ u, MemLp (ℓ u) 2 P)
    (hm : ∀ u, AEStronglyMeasurable[past (Sum.elim B A) 1] (ℓ u) P)
    (hbd : ∀ (p : U →₀ ℝ≥0) (q : ℝ) (G : Ω → ℝ), (p.sum fun _ a => (a : ℝ)) = 1 → AInt P B A G →
      (p.sum fun u a => (a : ℝ) * t u) ≤
        pp P (fun ω => (p.sum fun u a => (a : ℝ) * ℓ u ω) - q - G ω) + α * q) :
    ∃ F, IsBrownianPayoff P B A α F ∧ ∀ u, t u ≤ ∫ ω, F ω * ℓ u ω ∂P := by
  have : IsProbabilityMeasure P := h.independent.isProbabilityMeasure
  refine exists_payoff h hα ℓ t hℓ hm fun s q G hG => ?_
  set σ : ℝ := s.sum fun _ a => (a : ℝ) with hσ
  have hσ0 : 0 ≤ σ := Finset.sum_nonneg fun u _ => (s u).2
  rcases hσ0.eq_or_lt with h0 | hpos
  · have hs : s = 0 := by
      ext u
      by_contra hne
      have hu : u ∈ s.support := by
        rw [Finsupp.mem_support_iff]; intro h1; exact hne (by rw [h1]; rfl)
      have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun u _ => (s u).2)).1 h0.symm u hu
      exact hne h1
    subst hs
    simp only [Finsupp.sum_zero_index, zero_sub]
    have hX : Integrable (fun ω => -q - G ω) P :=
      (integrable_const _).sub (hG.1.integrable (by norm_num))
    have h1 := integral_le_pp hX
    rw [integral_sub (integrable_const _) (hG.1.integrable (by norm_num)),
      hG.integral_eq_zero h] at h1
    simp only [integral_const, probReal_univ, one_smul, sub_zero, smul_eq_mul, one_mul] at h1
    have h2 := pp_nonneg (P := P) (fun ω => -q - G ω)
    nlinarith
  · set c : ℝ≥0 := ⟨σ, hσ0⟩ with hc
    have hc0 : (c : ℝ) ≠ 0 := hpos.ne'
    set p : U →₀ ℝ≥0 := c⁻¹ • s with hp
    have hsum : ∀ f : U → ℝ, (p.sum fun u a => (a : ℝ) * f u) =
        σ⁻¹ * s.sum fun u a => (a : ℝ) * f u := by
      intro f
      rw [hp, Finsupp.sum_smul_index' (fun _ => by simp), Finsupp.sum, Finsupp.sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      simp only [smul_eq_mul, NNReal.coe_mul, NNReal.coe_inv]
      rw [mul_assoc]; rfl
    have h1 : (p.sum fun _ a => (a : ℝ)) = 1 := by
      have := hsum fun _ => 1
      simp only [mul_one] at this
      rw [this]; exact inv_mul_cancel₀ hpos.ne'
    have h2 := hbd p (σ⁻¹ * q) _ h1 (hG.smul σ⁻¹)
    simp only [hsum] at h2
    have h3 : (fun ω => σ⁻¹ * (s.sum fun u a => (a : ℝ) * ℓ u ω) - σ⁻¹ * q - σ⁻¹ * G ω) =
        fun ω => σ⁻¹ * ((s.sum fun u a => (a : ℝ) * ℓ u ω) - q - G ω) := by
      ext ω; ring
    rw [h3, pp_smul (inv_nonneg.2 hσ0)] at h2
    have h4 := mul_le_mul_of_nonneg_left h2 hσ0
    have h5 : σ * σ⁻¹ = 1 := mul_inv_cancel₀ hpos.ne'
    calc _ = σ * (σ⁻¹ * s.sum fun u a => (a : ℝ) * t u) := by rw [← mul_assoc, h5, one_mul]
      _ ≤ _ := h4
      _ = (σ * σ⁻¹) * pp P (fun ω => (s.sum fun u a => (a : ℝ) * ℓ u ω) - q - G ω)
          + (σ * σ⁻¹) * (α * q) := by ring
      _ = _ := by rw [h5, one_mul, one_mul]

/-- The dual values of a weight. -/
def dualSet (P : Measure Ω) (B A : Fin D → ℝ≥0 → Ω → ℝ) (α : ℝ) (ℓ : Ω → ℝ) : Set ℝ :=
  {x | ∃ (q : ℝ) (G : Ω → ℝ), AInt P B A G ∧ x = q * α + ∫ ω, max (ℓ ω - q - G ω) 0 ∂P}

/-- Let `0 ≤ α ≤ 1`, and let the weight be square-integrable and determined by the paths up to time
one. Its largest mean over the payoffs of level `α` is attained and is the infimum of the dual
values. -/
theorem strong_duality (h : IsBrownianFamily (Sum.elim B A) P) {α : ℝ} (hα : 0 ≤ α)
    (hα1 : α ≤ 1) {ℓ : Ω → ℝ} (hℓ : MemLp ℓ 2 P)
    (hm : AEStronglyMeasurable[past (Sum.elim B A) 1] ℓ P) :
    ∃ F, IsBrownianPayoff P B A α F ∧ IsGLB (dualSet P B A α ℓ) (∫ ω, F ω * ℓ ω ∂P) ∧
      ∀ F', IsBrownianPayoff P B A α F' → ∫ ω, F' ω * ℓ ω ∂P ≤ ∫ ω, F ω * ℓ ω ∂P := by
  have hconst : ∃ F, IsBrownianPayoff P B A α F := by
    obtain ⟨F, hF, _⟩ := exists_payoff_avg h hα hα1 (U := Empty) (fun u => u.elim)
      (fun u => u.elim) (fun u => u.elim) (fun u => u.elim) (fun p q G hp _ => by
        exfalso
        have : p = 0 := Subsingleton.elim _ _
        rw [this] at hp; simp at hp)
    exact ⟨F, hF⟩
  obtain ⟨F₀, hF₀⟩ := hconst
  have hlow : ∀ F, IsBrownianPayoff P B A α F → (∫ ω, F ω * ℓ ω ∂P) ∈ lowerBounds (dualSet P B A α ℓ) := by
    rintro F hF x ⟨q, G, hG, rfl⟩
    have := weak_duality h q hF hℓ hG
    unfold pp at this; linarith [mul_comm q α]
  have hne : (dualSet P B A α ℓ).Nonempty := ⟨_, 0, _, IsInt.zero, rfl⟩
  have hbb : BddBelow (dualSet P B A α ℓ) := ⟨_, hlow F₀ hF₀⟩
  obtain ⟨F, hF, h1⟩ := exists_payoff_avg h hα hα1 (U := Unit) (fun _ => ℓ)
    (fun _ => sInf (dualSet P B A α ℓ)) (fun _ => hℓ) (fun _ => hm) (fun p q G hp hG => by
      have e : ∀ x : ℝ, (p.sum fun _ a => (a : ℝ) * x) = x := by
        intro x
        rw [Finsupp.sum, ← Finset.sum_mul]
        rw [Finsupp.sum] at hp; rw [hp, one_mul]
      simp only [e]
      have := csInf_le hbb ⟨q, G, hG, rfl⟩
      unfold pp; linarith [mul_comm q α])
  have h2 : ∫ ω, F ω * ℓ ω ∂P = sInf (dualSet P B A α ℓ) :=
    le_antisymm (le_csInf hne fun x hx => hlow F hF hx) (h1 ())
  refine ⟨F, hF, ?_, fun F' hF' => ?_⟩
  · rw [h2]; exact isGLB_csInf hne hbb
  · rw [h2]; exact le_csInf hne fun x hx => hlow F' hF' hx

end MartingalePowerUnknownTickSizesSynthesis
