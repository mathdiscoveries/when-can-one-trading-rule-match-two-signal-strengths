/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module


public import MartingalePowerUnknownTickSizesSynthesis.Undecided

/-!
# The optimizer is binary and unique, and the dual formula
-/

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace MartingalePowerUnknownTickSizesSynthesis

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

section

variable {D : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {B A : Fin D → ℝ≥0 → Ω → ℝ}
  {α : ℝ} (h : IsBrownianFamily (Sum.elim B A) P)
include h

/-- The move of one coordinate of the evidence. -/
theorem nrm_evid_sub {ρ : ℝ} (hρ : ρ ^ 2 ≤ 1) (i : Fin D) {s : ℝ≥0} (hs : s ≤ 1) :
    MemLp (fun ω => evid B A ρ 1 ω i - evid B A ρ s ω i) 2 P ∧
      nrm P (fun ω => evid B A ρ 1 ω i - evid B A ρ s ω i) = √(1 - (s : ℝ)) := by
  have e : (fun ω => evid B A ρ 1 ω i - evid B A ρ s ω i) =
      lin (Sum.elim B A) (mvC ρ (Pi.single i 1) s) := by
    ext ω
    rw [mvC, lin_dC, Finset.sum_eq_single i, Finset.sum_eq_single i]
    · simp only [Pi.single_eq_same, evid_one ρ s]; ring
    · intro j _ hj; simp [Pi.single_eq_of_ne hj]
    · simp
    · intro j _ hj; simp [Pi.single_eq_of_ne hj]
    · simp
  rw [e]
  refine ⟨h.memLp _ ENNReal.ofNat_ne_top, ?_⟩
  rw [h.nrm_lin, covC_mvC hρ _ hs, Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [Pi.single_eq_of_ne hj]
  · simp

theorem evid_ne_zero {ρ : ℝ} (hρ : ρ ^ 2 ≤ 1) (i : Fin D) : ∀ᵐ ω ∂P, evid B A ρ 1 ω i ≠ 0 := by
  have h1 := h.hasLaw_lin (evC ρ 1 i)
  have hc : covC (evC ρ 1 i) (evC ρ 1 i) = 1 := by
    have := Real.sq_sqrt (show 0 ≤ 1 - ρ ^ 2 by linarith)
    simp only [evC, covC, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ite_true,
      reduceCtorEq, ite_false, min_self, NNReal.coe_one]
    nlinarith
  rw [hc] at h1
  have h2 : (gaussianReal 0 (1 : ℝ).toNNReal) {0} = 0 := by
    have : NullSingletonClass (gaussianReal 0 (1 : ℝ).toNNReal) :=
      nullSingletonClass_gaussianReal (by simp)
    exact measure_singleton 0
  rw [← h1.map_eq, Measure.map_apply (h.measurable_lin _) (measurableSet_singleton 0)] at h2
  rw [ae_iff]
  refine measure_mono_null (fun ω hω => ?_) h2
  simp only [ne_eq, not_not, Set.mem_ofPred_eq] at hω
  simp only [Set.mem_preimage, Set.mem_singleton_iff]
  rw [← hω, evid_eq]

/-- Let `D ≥ 1`, `0 < ρ < 1`, and let `π` be carried by a compact set of positive strengths. An
optimal payoff for `π` takes only the values `0` and `1`, almost surely. -/
theorem optimal_binary (hD : 0 < D) {K : Set ℝ} (hK : IsCompact K) (hpos : ∀ u ∈ K, 0 < u) {ρ : ℝ}
    (hρ : 0 < ρ ∧ ρ < 1) {π : Measure ℝ} (hπ : IsStrengthLaw K π) {F : Ω → ℝ}
    (hF : IsBrownianPayoff P B A α F)
    (hopt : ∀ F', IsBrownianPayoff P B A α F' → ∫ ω, F' ω * likMix π (evid B A ρ 1 ω) ∂P ≤
      ∫ ω, F ω * likMix π (evid B A ρ 1 ω) ∂P) :
    ∀ᵐ ω ∂P, F ω = 0 ∨ F ω = 1 := by
  have : IsProbabilityMeasure P := h.independent.isProbabilityMeasure
  have hρ2 : ρ ^ 2 ≤ 1 := by nlinarith [hρ.1, hρ.2]
  let i : Fin D := ⟨0, hD⟩
  have hF2 : MemLp F 2 P := hF.memLp h
  -- the event on which the payoff is not decided is null
  have key : ∀ σ : ℝ, (σ = 1 ∨ σ = -1) → ∀ ε δ : ℝ, 0 < ε → 0 < δ →
      P.real {ω | (2 * ε ≤ F ω ∧ F ω ≤ 1 - 2 * ε) ∧ 2 * δ ≤ σ * evid B A ρ 1 ω i} = 0 := by
    intro σ hσ ε δ hε hδ
    obtain ⟨C, hC0, hC⟩ := undecided_small h hK hpos hρ hπ hF hopt i hσ hε hδ
    refine le_antisymm (le_of_forall_pos_le_add fun η hη => ?_) measureReal_nonneg
    set M := C * 2 + 1 / ε ^ 2 + 1 / δ ^ 2 + 1 with hM
    have hM0 : 0 < M := by positivity
    set τ := min 1 (η / M) with hτ
    have hτ0 : 0 < τ := lt_min one_pos (by positivity)
    have hτ1 : τ ≤ 1 := min_le_left _ _
    obtain ⟨s₀, h0, h1⟩ := cm_late h hF τ hτ0
    obtain ⟨t2, ht2⟩ : ∃ t2 : ℝ≥0, (t2 : ℝ) = τ ^ 2 := ⟨⟨τ ^ 2, sq_nonneg τ⟩, rfl⟩
    have h2 : 1 - t2 < 1 := tsub_lt_self one_pos (by
      rw [← NNReal.coe_pos, ht2]; exact pow_pos hτ0 2)
    set s := max s₀ (1 - t2) with hs
    have hs1 : s < 1 := max_lt h0 h2
    have hn := h1 s (le_max_left _ _) hs1.le
    have hr : √(1 - (s : ℝ)) ≤ τ := by
      rw [Real.sqrt_le_left hτ0.le]
      have h3 : (1 : ℝ≥0) ≤ s + t2 := tsub_le_iff_right.1 (le_max_right _ _)
      have h4 : (1 : ℝ) ≤ s + t2 := by exact_mod_cast h3
      rw [ht2] at h4
      linarith
    obtain ⟨z2, zn⟩ := nrm_evid_sub h hρ2 i hs1.le
    have c1 := chebyshev (P := P) (hF2.sub (memLp_cm h hF s)) hε
    have c2 := chebyshev z2 hδ
    have c3 := hC s hs1
    set n1 := nrm P (fun ω => F ω - cm P B A s F ω) with hn1
    have hsub : {ω | (2 * ε ≤ F ω ∧ F ω ≤ 1 - 2 * ε) ∧ 2 * δ ≤ σ * evid B A ρ 1 ω i} ⊆
        ({ω | (ε ≤ cm P B A s F ω ∧ cm P B A s F ω ≤ 1 - ε) ∧ δ ≤ σ * evid B A ρ s ω i} ∪
          {ω | ε ≤ |(F - cm P B A s F) ω|}) ∪
          {ω | δ ≤ |evid B A ρ 1 ω i - evid B A ρ s ω i|} := by
      intro ω hω
      by_contra hcon
      simp only [Set.mem_union, Set.mem_ofPred_eq, Pi.sub_apply, not_or, not_le, not_and] at hcon hω
      obtain ⟨⟨q1, q2⟩, q3⟩ := hcon
      obtain ⟨⟨w1, w2⟩, w3⟩ := hω
      have a1 := abs_lt.1 q2
      have a2 := abs_lt.1 q3
      have := q1 ⟨by linarith, by linarith⟩
      rcases hσ with rfl | rfl <;> linarith
    have hP := (measureReal_mono hsub (measure_ne_top P _)).trans
      ((measureReal_union_le _ _).trans (add_le_add_left (measureReal_union_le _ _) _))
    have b1 : n1 ^ 2 ≤ τ := by
      have := nrm_nonneg (P := P) (fun ω => F ω - cm P B A s F ω)
      nlinarith
    have b2 : √(1 - (s : ℝ)) ^ 2 ≤ τ := by
      have := Real.sqrt_nonneg (1 - (s : ℝ)); nlinarith
    have b3 : C * (n1 + √(1 - (s : ℝ))) ≤ C * (2 * τ) :=
      mul_le_mul_of_nonneg_left (by linarith) hC0
    have b4 : n1 ^ 2 / ε ^ 2 ≤ τ / ε ^ 2 := by gcongr
    have b5 : √(1 - (s : ℝ)) ^ 2 / δ ^ 2 ≤ τ / δ ^ 2 := by gcongr
    have b6 : M * τ ≤ η := by
      calc M * τ ≤ M * (η / M) := mul_le_mul_of_nonneg_left (min_le_right _ _) hM0.le
        _ = η := by field_simp
    have c1' : P.real {ω | ε ≤ |(F - cm P B A s F) ω|} ≤ n1 ^ 2 / ε ^ 2 := c1
    rw [zn] at c2
    have b7 : M * τ = C * (2 * τ) + τ / ε ^ 2 + τ / δ ^ 2 + τ := by rw [hM]; ring
    linarith
  have key2 : ∀ σ : ℝ, (σ = 1 ∨ σ = -1) →
      ∀ᵐ ω ∂P, ¬ ((0 < F ω ∧ F ω < 1) ∧ 0 < σ * evid B A ρ 1 ω i) := by
    intro σ hσ
    have h1 : ∀ n : ℕ, ∀ᵐ ω ∂P, ¬ ((2 * (1 / ((n : ℝ) + 1)) ≤ F ω ∧
        F ω ≤ 1 - 2 * (1 / ((n : ℝ) + 1))) ∧ 2 * (1 / ((n : ℝ) + 1)) ≤ σ * evid B A ρ 1 ω i) := by
      intro n
      have hn : 0 < 1 / ((n : ℝ) + 1) := by positivity
      have := key σ hσ _ _ hn hn
      rw [measureReal_eq_zero_iff] at this
      rw [ae_iff]; simpa only [not_not] using this
    filter_upwards [ae_all_iff.2 h1] with ω hω
    rintro ⟨⟨w1, w2⟩, w3⟩
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show 0 < min (min (F ω) (1 - F ω))
      (σ * evid B A ρ 1 ω i) / 2 from half_pos (lt_min (lt_min w1 (by linarith)) w3))
    have q1 := min_le_left (min (F ω) (1 - F ω)) (σ * evid B A ρ 1 ω i)
    have q2 := min_le_right (min (F ω) (1 - F ω)) (σ * evid B A ρ 1 ω i)
    have q3 := min_le_left (F ω) (1 - F ω)
    have q4 := min_le_right (F ω) (1 - F ω)
    exact hω n ⟨⟨by linarith, by linarith⟩, by linarith⟩
  filter_upwards [hF.1, key2 1 (Or.inl rfl), key2 (-1) (Or.inr rfl), evid_ne_zero h hρ2 i]
    with ω h1 h2 h3 h4
  by_contra hcon
  rw [not_or] at hcon
  have p1 : 0 < F ω := lt_of_le_of_ne h1.1 (Ne.symm hcon.1)
  have p2 : F ω < 1 := lt_of_le_of_ne h1.2 hcon.2
  rcases lt_or_gt_of_ne h4 with h5 | h5
  · exact h3 ⟨⟨p1, p2⟩, by linarith⟩
  · exact h2 ⟨⟨p1, p2⟩, by linarith⟩

/-- A weighted average of two payoffs of the same level is a payoff of that level. -/
theorem payoff_average {F F' : Ω → ℝ} (hF : IsBrownianPayoff P B A α F)
    (hF' : IsBrownianPayoff P B A α F') {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    IsBrownianPayoff P B A α fun ω => (1 - t) * F ω + t * F' ω := by
  refine ⟨?_, ?_⟩
  · filter_upwards [hF.1, hF'.1] with ω h2 h3
    constructor <;> nlinarith [h2.1, h2.2, h3.1, h3.2]
  · have e : (fun ω => (1 - t) * F ω + t * F' ω - α) =
        fun ω => (1 - t) * (F ω - α) + t * (F' ω - α) := by ext ω; ring
    rw [e]
    exact isIto_iff_B.2 (IsInt.add h ((isIto_iff_B.1 hF.2).smul _) ((isIto_iff_B.1 hF'.2).smul _))

/-- Let `D ≥ 1`, `0 < ρ < 1`, and let `π` be carried by a compact set of positive strengths. Two
optimal payoffs for `π` agree almost surely. -/
theorem optimal_unique (hD : 0 < D) {K : Set ℝ} (hK : IsCompact K) (hpos : ∀ u ∈ K, 0 < u) {ρ : ℝ}
    (hρ : 0 < ρ ∧ ρ < 1) {π : Measure ℝ} (hπ : IsStrengthLaw K π) {F G : Ω → ℝ}
    (hF : IsBrownianPayoff P B A α F) (hG : IsBrownianPayoff P B A α G)
    (hopt : ∀ F', IsBrownianPayoff P B A α F' → ∫ ω, F' ω * likMix π (evid B A ρ 1 ω) ∂P ≤
      ∫ ω, F ω * likMix π (evid B A ρ 1 ω) ∂P)
    (heq : ∫ ω, G ω * likMix π (evid B A ρ 1 ω) ∂P = ∫ ω, F ω * likMix π (evid B A ρ 1 ω) ∂P) :
    G =ᵐ[P] F := by
  have := hπ.1
  obtain ⟨b, -, hb⟩ := exists_amp_ae (D := D) hK
  have hℓ := memLp_likMix h (hb π hπ) ρ 1 (p := 2) ENNReal.ofNat_ne_top
  have hM := payoff_average h hF hG (t := 1 / 2) (by norm_num) (by norm_num)
  have hF2 : MemLp F 2 P := hF.memLp h
  have hG2 : MemLp G 2 P := hG.memLp h
  have hval : ∫ ω, ((1 - 1 / 2) * F ω + 1 / 2 * G ω) * likMix π (evid B A ρ 1 ω) ∂P =
      ∫ ω, F ω * likMix π (evid B A ρ 1 ω) ∂P := by
    have e : (fun ω => ((1 - 1 / 2) * F ω + 1 / 2 * G ω) * likMix π (evid B A ρ 1 ω)) = fun ω =>
        (1 / 2) * (F ω * likMix π (evid B A ρ 1 ω)) +
          (1 / 2) * (G ω * likMix π (evid B A ρ 1 ω)) := by ext ω; ring
    rw [e, integral_add ((integrable_mul' hF2 hℓ).const_mul _)
      ((integrable_mul' hG2 hℓ).const_mul _), integral_const_mul, integral_const_mul, heq]
    ring
  have b1 := optimal_binary h hD hK hpos hρ hπ hM fun F' hF' => by rw [hval]; exact hopt F' hF'
  have b2 := optimal_binary h hD hK hpos hρ hπ hF hopt
  have b3 := optimal_binary h hD hK hpos hρ hπ hG fun F' hF' => by rw [heq]; exact hopt F' hF'
  filter_upwards [b1, b2, b3] with ω h1 h2 h3
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3 <;>
    rw [h2, h3] at h1 ⊢ <;> norm_num at h1

end

/-- **The Brownian optimizer and the dual formula.** For `0 < ρ < 1` and any Borel probability `π`
on a compact set of positive strengths, the value `V(π)` is attained in the feasible set. The
optimizer is unique up to null sets and takes only the values `0` and `1`. Moreover `V(π)` is the
infimum of `q α + E (L_π(Z₁) - q - ∫₀¹ g_t · dA_t)₊` over real `q` and square-integrable `g` that
are predictable for the joint filtration. -/
theorem brownian_optimizer_and_duality.{u} (ρ : ℝ) (hρ : 0 < ρ ∧ ρ < 1)
    (α : ℝ) (hα : 0 < α ∧ α < 1) (m : ℕ) (hm : 1 ≤ m)
    (K : Set ℝ) (hK : IsCompact K) (hpos : ∀ u ∈ K, 0 < u)
    (π : Measure ℝ) (hπ : IsStrengthLaw K π)
    (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (B A : Fin (2 ^ m) → ℝ≥0 → Ω → ℝ) (hW : IsBrownianFamily (Sum.elim B A) P) :
    (∃ F, IsBrownianPayoff P B A α F ∧
      weightedMean P B A ρ π F = brownianValue P B A ρ α π ∧
      (∀ᵐ ω ∂P, F ω = 0 ∨ F ω = 1) ∧
      ∀ F', IsBrownianPayoff P B A α F' →
        weightedMean P B A ρ π F' = brownianValue P B A ρ α π → F' =ᵐ[P] F) ∧
    IsGLB {x : ℝ | ∃ (q : ℝ) (G : Ω → ℝ), IsItoIntegral P (Sum.elim B A) A G ∧
        x = q * α + ∫ ω, max (likMix π (evidence B A ρ ω) - q - G ω) 0 ∂P}
      (brownianValue P B A ρ α π) := by
  have := hπ.1
  have hD : 0 < 2 ^ m := by positivity
  obtain ⟨b, -, hb⟩ := exists_amp_ae (D := 2 ^ m) hK
  obtain ⟨⟨F, hF, h1⟩, h2, h3⟩ := value_spec hW ⟨hα.1.le, hα.2.le⟩ (hb π hπ) ρ
  have hopt : ∀ F', IsBrownianPayoff P B A α F' →
      weightedMean P B A ρ π F' ≤ weightedMean P B A ρ π F := fun F' hF' => by
    rw [h1]; exact h2 F' hF'
  refine ⟨⟨F, hF, h1, optimal_binary hW hD hK hpos hρ hπ hF hopt, fun F' hF' h4 =>
    optimal_unique hW hD hK hpos hρ hπ hF hF' hopt (h4.trans h1.symm)⟩, ?_⟩
  have e : {x : ℝ | ∃ (q : ℝ) (G : Ω → ℝ), IsItoIntegral P (Sum.elim B A) A G ∧
        x = q * α + ∫ ω, max (likMix π (evidence B A ρ ω) - q - G ω) 0 ∂P} =
      dualSet P B A α fun ω => likMix π (evid B A ρ 1 ω) := by
    ext x
    simp only [dualSet, Set.mem_ofPred_eq, isIto_iff_A]; rfl
  rw [e]; exact h3

end MartingalePowerUnknownTickSizesSynthesis
