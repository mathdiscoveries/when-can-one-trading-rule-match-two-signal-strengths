/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module


public import MartingalePowerUnknownTickSizesSynthesis.Grow
public import MartingalePowerUnknownTickSizesSynthesis.Loss

/-!
# A finite net of strength laws
-/

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace MartingalePowerUnknownTickSizesSynthesis

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators Classical NNReal ENNReal

theorem law_integrable {K : Set ℝ} {π : Measure ℝ} (hπ : IsStrengthLaw K π) {φ : ℝ → ℝ}
    (hφ : Measurable φ) {C : ℝ} (hC : ∀ u ∈ K, |φ u| ≤ C) : Integrable φ π := by
  have := hπ.1
  refine Integrable.of_bound hφ.aestronglyMeasurable C ?_
  filter_upwards [ae_mem_of_strengthLaw hπ] with u hu
  exact hC u hu

theorem law_mono {K : Set ℝ} {π : Measure ℝ} (hπ : IsStrengthLaw K π) {φ ψ : ℝ → ℝ}
    (hφ : Integrable φ π) (hψ : Integrable ψ π) (h : ∀ u ∈ K, φ u ≤ ψ u) :
    ∫ u, φ u ∂π ≤ ∫ u, ψ u ∂π := by
  refine integral_mono_ae hφ hψ ?_
  filter_upwards [ae_mem_of_strengthLaw hπ] with u hu
  exact h u hu

theorem law_const {K : Set ℝ} {π : Measure ℝ} (hπ : IsStrengthLaw K π) (c : ℝ) :
    ∫ _u, c ∂π = c := by
  have := hπ.1
  simp

/-- The law with finitely many atoms. -/
def atoms {T : Finset ℝ} (q : {x // x ∈ T} → ℝ) : Measure ℝ :=
  ∑ v, ENNReal.ofReal (q v) • Measure.dirac (v : ℝ)

theorem integral_atoms {T : Finset ℝ} {q : {x // x ∈ T} → ℝ} (hq : ∀ v, 0 ≤ q v) (φ : ℝ → ℝ) :
    ∫ u, φ u ∂(atoms q) = ∑ v, q v * φ v := by
  unfold atoms
  rw [integral_finsetSum_measure fun v _ =>
    (integrable_dirac (by simp [enorm_lt_top])).smul_measure ENNReal.ofReal_ne_top]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hq v), smul_eq_mul]

theorem atoms_law {K : Set ℝ} (hK : MeasurableSet K) {T : Finset ℝ} (hT : ∀ v ∈ T, v ∈ K)
    {q : {x // x ∈ T} → ℝ} (hq : ∀ v, 0 ≤ q v) (h1 : ∑ v, q v = 1) : IsStrengthLaw K (atoms q) := by
  constructor
  · constructor
    unfold atoms
    simp only [Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply, smul_eq_mul,
      measure_univ, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg fun v _ => hq v, h1, ENNReal.ofReal_one]
  · unfold atoms
    simp only [Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply, smul_eq_mul]
    refine Finset.sum_eq_zero fun v _ => ?_
    rw [Measure.dirac_apply' _ hK.compl, Set.indicator_of_notMem (by simp [hT v v.2]), mul_zero]

/-- The finite probability vectors form a compact set. -/
theorem isCompact_weights (T : Type*) [Fintype T] :
    IsCompact {p : T → ℝ | (∀ v, 0 ≤ p v) ∧ ∑ v, p v = 1} := by
  refine IsCompact.of_isClosed_subset (isCompact_Icc (a := (0 : T → ℝ)) (b := 1)) ?_ ?_
  · have e : {p : T → ℝ | (∀ v, 0 ≤ p v) ∧ ∑ v, p v = 1} =
        (⋂ v, {p : T → ℝ | 0 ≤ p v}) ∩ {p : T → ℝ | ∑ v, p v = 1} := by ext; simp
    rw [e]
    exact (isClosed_iInter fun v => isClosed_le continuous_const (continuous_apply v)).inter
      (isClosed_eq (by fun_prop) continuous_const)
  · rintro p ⟨h0, h1⟩
    refine ⟨h0, fun v => ?_⟩
    change p v ≤ 1
    rw [← h1]
    exact Finset.single_le_sum (fun w _ => h0 w) (Finset.mem_univ v)

/-- Finitely many strength laws approximate all of them, on bounded equicontinuous functions. -/
theorem law_net {K : Set ℝ} (hK : IsCompact K) {δ η C : ℝ} (hδ : 0 < δ) (hη : 0 < η) (hC : 0 ≤ C) :
    ∃ N : Set (Measure ℝ), N.Finite ∧ (∀ π ∈ N, IsStrengthLaw K π) ∧
      ∀ π, IsStrengthLaw K π → ∃ π₀ ∈ N, ∀ φ : ℝ → ℝ, Measurable φ → (∀ u ∈ K, |φ u| ≤ C) →
        (∀ u ∈ K, ∀ v ∈ K, |u - v| ≤ δ → |φ u - φ v| ≤ η) →
          |∫ u, φ u ∂π - ∫ u, φ u ∂π₀| ≤ 2 * η := by
  obtain ⟨t, htK, htf, hcov⟩ := finite_cover_balls_of_compact hK hδ
  set T := htf.toFinset with hT
  have hTK : ∀ v ∈ T, v ∈ K := fun v hv => htK (htf.mem_toFinset.1 hv)
  set ρ := η / (C * T.card + 1) with hρ
  have hρ0 : 0 < ρ := by positivity
  obtain ⟨Q, hQs, hQf, hQcov⟩ := finite_cover_balls_of_compact
    (isCompact_weights {x // x ∈ T}) hρ0
  refine ⟨atoms '' Q, hQf.image _, ?_, fun π hπ => ?_⟩
  · rintro _ ⟨q, hq, rfl⟩
    exact atoms_law hK.measurableSet hTK (hQs hq).1 (hQs hq).2
  have hP := hπ.1
  -- a partition of unity on `K`
  set χ : {x // x ∈ T} → ℝ → ℝ := fun v u => max 0 (δ - |u - v|) with hχ
  set Z : ℝ → ℝ := fun u => ∑ v, χ v u with hZ
  have χ0 : ∀ v u, 0 ≤ χ v u := fun v u => le_max_left _ _
  have Z0 : ∀ u, 0 ≤ Z u := fun u => Finset.sum_nonneg fun v _ => χ0 v u
  have Zpos : ∀ u ∈ K, 0 < Z u := fun u hu => by
    obtain ⟨v, hv, huv⟩ := Set.mem_iUnion₂.1 (hcov hu)
    have huv' : |u - v| < δ := by rw [← Real.dist_eq]; exact huv
    have hvT : v ∈ T := htf.mem_toFinset.2 hv
    refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun w _ => χ0 w u) (Finset.mem_univ ⟨v, hvT⟩))
    exact lt_max_of_lt_right (by linarith)
  set g : {x // x ∈ T} → ℝ → ℝ := fun v u => χ v u / Z u with hg
  have χm : ∀ v, Measurable (χ v) := fun v => by
    have : Continuous (χ v) := by simp only [hχ]; fun_prop
    exact this.measurable
  have gm : ∀ v, Measurable (g v) := fun v =>
    (χm v).div (Finset.measurable_fun_sum _ fun w _ => χm w)
  have g0 : ∀ v u, 0 ≤ g v u := fun v u => div_nonneg (χ0 v u) (Z0 u)
  have g1 : ∀ u ∈ K, ∑ v, g v u = 1 := fun u hu => by
    simp only [hg]; rw [← Finset.sum_div]; exact div_self (Zpos u hu).ne'
  have gle : ∀ v u, u ∈ K → |g v u| ≤ 1 := fun v u hu => by
    rw [abs_of_nonneg (g0 v u), ← g1 u hu]
    exact Finset.single_le_sum (fun w _ => g0 w u) (Finset.mem_univ v)
  have gi : ∀ v, Integrable (g v) π := fun v => law_integrable hπ (gm v) (gle v)
  set p : {x // x ∈ T} → ℝ := fun v => ∫ u, g v u ∂π with hp
  have hpS : p ∈ {p : {x // x ∈ T} → ℝ | (∀ v, 0 ≤ p v) ∧ ∑ v, p v = 1} := by
    refine ⟨fun v => integral_nonneg (g0 v), ?_⟩
    simp only [hp]
    rw [← integral_finsetSum _ fun v _ => gi v, ← law_const hπ 1]
    refine integral_congr_ae ?_
    filter_upwards [ae_mem_of_strengthLaw hπ] with u hu
    exact g1 u hu
  obtain ⟨q, hq, hpq⟩ := Set.mem_iUnion₂.1 (hQcov hpS)
  refine ⟨atoms q, ⟨q, hq, rfl⟩, fun φ hφ hφC hφe => ?_⟩
  rw [integral_atoms (hQs hq).1]
  have a1 : |∫ u, φ u ∂π - ∑ v, p v * φ v| ≤ η := by
    have e1 : ∑ v, p v * φ v = ∫ u, ∑ v, g v u * φ v ∂π := by
      rw [integral_finsetSum _ fun v _ => (gi v).mul_const _]
      exact Finset.sum_congr rfl fun v _ => (integral_mul_const _ _).symm
    rw [e1, ← integral_sub (law_integrable hπ hφ hφC)
      (integrable_finsetSum _ fun v _ => (gi v).mul_const _)]
    have e2 : ∀ᵐ u ∂π, ‖φ u - ∑ v, g v u * φ v‖ ≤ η := by
      filter_upwards [ae_mem_of_strengthLaw hπ] with u hu
      have e3 : φ u - ∑ v, g v u * φ v = ∑ v, g v u * (φ u - φ v) := by
        simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, g1 u hu, one_mul]
      rw [Real.norm_eq_abs, e3]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc _ ≤ ∑ v, g v u * η := Finset.sum_le_sum fun v _ => by
            rw [abs_mul, abs_of_nonneg (g0 v u)]
            by_cases hd : |u - v| ≤ δ
            · exact mul_le_mul_of_nonneg_left (hφe u hu v (hTK v v.2) hd) (g0 v u)
            · have : g v u = 0 := by
                simp only [hg, hχ]
                rw [max_eq_left (by linarith [not_le.1 hd]), zero_div]
              rw [this, zero_mul, zero_mul]
        _ = η := by rw [← Finset.sum_mul, g1 u hu, one_mul]
    have := norm_integral_le_of_norm_le_const e2
    simpa using this
  have a2 : |∑ v, p v * φ v - ∑ v, q v * φ v| ≤ η := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ _v : {x // x ∈ T}, ρ * C := Finset.sum_le_sum fun v _ => by
          rw [← sub_mul, abs_mul]
          have : |p v - q v| ≤ ρ := by
            rw [← Real.dist_eq]; exact (dist_le_pi_dist p q v).trans (le_of_lt hpq)
          exact mul_le_mul this (hφC v (hTK v v.2)) (abs_nonneg _) hρ0.le
      _ = ρ * (C * T.card) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]; ring
      _ ≤ ρ * (C * T.card + 1) := by gcongr; linarith
      _ = η := by rw [hρ]; field_simp
  have := abs_sub_le (∫ u, φ u ∂π) (∑ v, p v * φ v) (∑ v, q v * φ v)
  linarith

end MartingalePowerUnknownTickSizesSynthesis
