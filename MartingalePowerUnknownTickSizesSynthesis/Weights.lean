/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import MartingalePowerUnknownTickSizesSynthesis.Payoff
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# The weights `L_u` and `L_π`

A product of hyperbolic cosines is an average of exponentials over signs. This gives moments of
every order for the weights at the evidence, continuity in the strength, and the exchange of the
mean with the average over strengths.
-/

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace MartingalePowerUnknownTickSizesSynthesis

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

variable {D : ℕ}

/-- The product `∏ cosh(b zᵢ)`. -/
def ch (b : ℝ) (z : Fin D → ℝ) : ℝ := ∏ i, Real.cosh (b * z i)

theorem ch_eq_sum (b : ℝ) (z : Fin D → ℝ) :
    ch b z = (1 / 2) ^ D * ∑ ε : Fin D → Bool, Real.exp (b * ∑ i, sgn (ε i) * z i) := by
  have h1 : ∀ i, Real.cosh (b * z i) = (1 / 2) * ∑ e : Bool, Real.exp (b * (sgn e * z i)) := by
    intro i
    rw [Fintype.sum_bool, Real.cosh_eq]
    simp only [sgn, ite_true, Bool.false_eq_true, ite_false]
    rw [show b * (1 * z i) = b * z i by ring, show b * (-1 * z i) = -(b * z i) by ring]; ring
  simp only [ch, h1]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  refine Finset.sum_congr rfl fun ε _ => ?_
  rw [← Real.exp_sum, Finset.mul_sum]

theorem one_le_ch (b : ℝ) (z : Fin D → ℝ) : 1 ≤ ch b z :=
  Finset.one_le_prod₀ fun _ _ => Real.one_le_cosh _

theorem ch_pos (b : ℝ) (z : Fin D → ℝ) : 0 < ch b z := lt_of_lt_of_le one_pos (one_le_ch b z)

theorem ch_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (z : Fin D → ℝ) : ch a z ≤ ch b z := by
  refine Finset.prod_le_prod₀ (fun i _ => (Real.cosh_pos _).le) fun i _ => ?_
  rw [Real.cosh_le_cosh, abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg (ha.trans hab)]
  gcongr

theorem ch_sq_le (b : ℝ) (z : Fin D → ℝ) : ch b z ^ 2 ≤ ch (2 * b) z := by
  rw [ch, ch, ← Finset.prod_pow]
  refine Finset.prod_le_prod₀ (fun i _ => sq_nonneg _) fun i _ => ?_
  rw [mul_assoc, Real.cosh_two_mul]
  nlinarith [Real.cosh_sq (b * z i), sq_nonneg (Real.sinh (b * z i))]

theorem continuous_ch : Continuous fun p : ℝ × (Fin D → ℝ) => ch p.1 p.2 := by
  unfold ch; fun_prop

theorem exp_abs_le_ch {b : ℝ} (hb : 0 ≤ b) (z : Fin D → ℝ) (i : Fin D) :
    Real.exp (b * |z i|) ≤ 2 * ch b z := by
  have h1 : Real.exp (b * |z i|) ≤ 2 * Real.cosh (b * z i) := by
    rw [← Real.cosh_abs, abs_mul, abs_of_nonneg hb, Real.cosh_eq]
    have := Real.exp_pos (-(b * |z i|))
    linarith
  have h2 : Real.cosh (b * z i) ≤ ch b z := by
    classical
    rw [ch, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    refine le_mul_of_one_le_right (Real.cosh_pos _).le ?_
    have : ∀ s : Finset (Fin D), (1 : ℝ) ≤ ∏ j ∈ s, Real.cosh (b * z j) := fun s => by
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha]; exact one_le_mul_of_one_le_of_one_le (Real.one_le_cosh _) ih
    exact this _
  linarith

/-- The amplitude `a_u`. -/
def amp (D : ℕ) (u : ℝ) : ℝ := √(u * √(2 / D))

theorem amp_nonneg (u : ℝ) : 0 ≤ amp D u := Real.sqrt_nonneg _
theorem amp_mono {u v : ℝ} (h : u ≤ v) : amp D u ≤ amp D v := by unfold amp; gcongr

theorem continuous_amp : Continuous (amp D) := by unfold amp; fun_prop

theorem lik_eq (u : ℝ) (z : Fin D → ℝ) :
    lik u z = Real.exp (-(D : ℝ) * amp D u ^ 2 / 2) * ch (amp D u) z := rfl

theorem lik_pos (u : ℝ) (z : Fin D → ℝ) : 0 < lik u z := mul_pos (Real.exp_pos _) (ch_pos _ _)

theorem lik_le {u : ℝ} {b : ℝ} (hb : amp D u ≤ b) (z : Fin D → ℝ) : lik u z ≤ ch b z := by
  rw [lik_eq]
  refine (mul_le_of_le_one_left (ch_pos _ _).le ?_).trans (ch_mono (amp_nonneg _) hb z)
  rw [Real.exp_le_one_iff]
  have h1 : (0 : ℝ) ≤ D := Nat.cast_nonneg D
  nlinarith [mul_nonneg h1 (sq_nonneg (amp D u))]

theorem continuous_lik : Continuous fun p : ℝ × (Fin D → ℝ) => lik p.1 p.2 := by
  unfold lik; fun_prop

theorem measurable_likMix (π : Measure ℝ) [SFinite π] : Measurable (likMix (D := D) π) := by
  have h1 : StronglyMeasurable (Function.uncurry fun (u : ℝ) (z : Fin D → ℝ) => lik u z) :=
    continuous_lik.stronglyMeasurable
  exact h1.integral_prod_left.measurable

theorem likMix_dirac (u : ℝ) (z : Fin D → ℝ) : likMix (Measure.dirac u) z = lik u z := by
  rw [likMix, integral_dirac]

/-- A bound for all amplitudes over a compact set. -/
theorem exists_amp_bound {K : Set ℝ} (hK : IsCompact K) : ∃ b : ℝ, 0 ≤ b ∧ ∀ u ∈ K, amp D u ≤ b := by
  obtain ⟨b, hb⟩ := (hK.image (continuous_amp (D := D))).bddAbove
  exact ⟨max b 0, le_max_right _ _, fun u hu => (hb ⟨u, hu, rfl⟩).trans (le_max_left _ _)⟩

theorem ae_mem_of_strengthLaw {K : Set ℝ} {π : Measure ℝ} (hπ : IsStrengthLaw K π) :
    ∀ᵐ u ∂π, u ∈ K := by
  rw [ae_iff]; exact hπ.2

theorem integrable_lik {b : ℝ} {π : Measure ℝ} [IsFiniteMeasure π]
    (hb : ∀ᵐ u ∂π, amp D u ≤ b) (z : Fin D → ℝ) : Integrable (fun u => lik u z) π := by
  refine Integrable.of_bound (C := ch b z)
    (continuous_lik.comp (Continuous.prodMk_left z)).aestronglyMeasurable (hb.mono fun u hu => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (lik_pos u z)]; exact lik_le hu z

theorem likMix_nonneg (π : Measure ℝ) (z : Fin D → ℝ) : 0 ≤ likMix π z :=
  integral_nonneg fun u => (lik_pos u z).le

theorem likMix_le {b : ℝ} {π : Measure ℝ} [IsProbabilityMeasure π]
    (hb : ∀ᵐ u ∂π, amp D u ≤ b) (z : Fin D → ℝ) : likMix π z ≤ ch b z := by
  have := integral_mono_ae (integrable_lik hb z) (integrable_const (ch b z))
    (hb.mono fun u hu => lik_le hu z)
  simpa [likMix] using this

section Prob

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {ι : Type*} {W : ι → ℝ≥0 → Ω → ℝ}
  [Fintype ι] [DecidableEq ι]

namespace IsBrownianFamily

theorem memLp_exp (h : IsBrownianFamily W P) (c : Comb ι) {p : ℝ≥0∞} (hp : p ≠ ∞) :
    MemLp (fun ω => Real.exp (lin W c ω)) p P := by
  have : IsProbabilityMeasure P := h.independent.isProbabilityMeasure
  have hm : AEStronglyMeasurable (fun ω => Real.exp (lin W c ω)) P :=
    (Real.measurable_exp.comp (h.measurable_lin c)).aestronglyMeasurable
  have hi : ∀ q : ℝ, Integrable (fun ω => Real.exp (q * lin W c ω)) P := fun q => by
    have h1 := h.hasLaw_lin c
    have h2 := integrable_exp_mul_gaussianReal (μ := 0) (v := (covC c c).toNNReal) q
    rw [← h1.map_eq] at h2
    exact h2.comp_aemeasurable h1.aemeasurable
  rcases eq_or_ne p 0 with rfl | hp0
  · exact memLp_zero_iff_aestronglyMeasurable.2 hm
  · rw [← integrable_norm_rpow_iff hm hp0 hp]
    refine (hi p.toReal).congr (Eventually.of_forall fun ω => ?_)
    simp only [Function.comp_apply, Real.norm_eq_abs, Real.abs_exp]
    rw [← Real.exp_mul, mul_comm]

/-- Scaling and adding finitely many combinations. -/
theorem exists_comb_sum (a : Fin D → ℝ) (c : Fin D → Comb ι) :
    ∃ d : Comb ι, ∀ ω : Ω, lin W d ω = ∑ i, a i * lin W (c i) ω := by
  classical
  have h1 : ∀ s : Finset (Fin D), ∃ d : Comb ι, ∀ ω : Ω, lin W d ω = ∑ i ∈ s, a i * lin W (c i) ω := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨[], by simp⟩
    | insert i s hi ih =>
      obtain ⟨d, hd⟩ := ih
      refine ⟨(c i).map (fun x => (a i * x.1, x.2)) ++ d, fun ω => ?_⟩
      rw [lin_append, hd, Finset.sum_insert hi]
      congr 1
      rw [lin, List.map_map, lin, ← List.sum_map_mul_left]
      congr 1
      refine List.map_congr_left fun x _ => ?_
      simp [mul_assoc]
  exact h1 Finset.univ

theorem memLp_ch (h : IsBrownianFamily W P) (c : Fin D → Comb ι) (b : ℝ) {p : ℝ≥0∞} (hp : p ≠ ∞) :
    MemLp (fun ω => ch b fun i => lin W (c i) ω) p P := by
  choose d hd using fun ε : Fin D → Bool => exists_comb_sum (W := W) (fun i => b * sgn (ε i)) c
  have h1 : MemLp (fun ω => ∑ ε : Fin D → Bool, Real.exp (lin W (d ε) ω)) p P :=
    memLp_finsetSum _ fun ε _ => h.memLp_exp (d ε) hp
  have h2 : (fun ω => ch b fun i => lin W (c i) ω) =
      fun ω => (1 / 2 : ℝ) ^ D * ∑ ε : Fin D → Bool, Real.exp (lin W (d ε) ω) := by
    funext ω
    rw [ch_eq_sum]
    simp only [hd, Finset.mul_sum, mul_assoc]
  rw [h2]
  exact h1.const_mul _

end IsBrownianFamily

end Prob

section Evidence

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {B A : Fin D → ℝ≥0 → Ω → ℝ}

/-- The evidence coordinate `ρ B_i(t) + √(1 - ρ²) A_i(t)` as a combination. -/
def evC (ρ : ℝ) (t : ℝ≥0) (i : Fin D) : Comb (Fin D ⊕ Fin D) :=
  [(ρ, Sum.inl i, t), (√(1 - ρ ^ 2), Sum.inr i, t)]

/-- The evidence at time `t`. -/
def evid (B A : Fin D → ℝ≥0 → Ω → ℝ) (ρ : ℝ) (t : ℝ≥0) (ω : Ω) : Fin D → ℝ :=
  fun i => ρ * B i t ω + √(1 - ρ ^ 2) * A i t ω

theorem evid_eq (ρ : ℝ) (t : ℝ≥0) (ω : Ω) :
    evid B A ρ t ω = fun i => lin (Sum.elim B A) (evC ρ t i) ω := by
  ext i; simp [evid, evC]

theorem measurable_past_evid (ρ : ℝ) {t s : ℝ≥0} (hts : t ≤ s) :
    Measurable[past (Sum.elim B A) s] (evid B A ρ t) := by
  refine @Measurable.of_eval _ _ _ (past (Sum.elim B A) s) _ _ fun i => ?_
  exact ((measurable_past (W := Sum.elim B A) (Sum.inl i) hts).const_mul ρ).add
    ((measurable_past (W := Sum.elim B A) (Sum.inr i) hts).const_mul _)

variable (h : IsBrownianFamily (Sum.elim B A) P)
include h

theorem measurable_evid (ρ : ℝ) (t : ℝ≥0) : Measurable (evid B A ρ t) :=
  (measurable_past_evid (B := B) (A := A) (t := t) (s := t) ρ le_rfl).mono (h.past_le t) le_rfl

theorem memLp_ch_evid (ρ : ℝ) (t : ℝ≥0) (b : ℝ) {p : ℝ≥0∞} (hp : p ≠ ∞) :
    MemLp (fun ω => ch b (evid B A ρ t ω)) p P := by
  simp_rw [evid_eq]; exact h.memLp_ch _ b hp

theorem memLp_likMix {b : ℝ} {π : Measure ℝ} [IsProbabilityMeasure π]
    (hb : ∀ᵐ u ∂π, amp D u ≤ b) (ρ : ℝ) (t : ℝ≥0) {p : ℝ≥0∞} (hp : p ≠ ∞) :
    MemLp (fun ω => likMix π (evid B A ρ t ω)) p P := by
  refine (memLp_ch_evid h ρ t b hp).mono
    ((measurable_likMix π).comp (measurable_evid h ρ t)).aestronglyMeasurable
    (Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (likMix_nonneg _ _),
    abs_of_pos (ch_pos _ _)]
  exact likMix_le hb _

theorem memLp_lik (u : ℝ) (ρ : ℝ) (t : ℝ≥0) {p : ℝ≥0∞} (hp : p ≠ ∞) :
    MemLp (fun ω => lik u (evid B A ρ t ω)) p P := by
  have := memLp_likMix h (π := Measure.dirac u) (b := amp D u)
    (by rw [ae_dirac_eq]; exact Filter.eventually_pure.2 (le_refl (amp D u))) ρ t hp
  simpa only [likMix_dirac] using this

/-- The mean against `L_π` is the average over strengths of the means against `L_u`. -/
theorem weightedMean_eq_integral {b : ℝ} {π : Measure ℝ} [IsProbabilityMeasure π]
    (hb : ∀ᵐ u ∂π, amp D u ≤ b) (ρ : ℝ) {F : Ω → ℝ} (hF : AEStronglyMeasurable F P)
    (hF1 : ∀ᵐ ω ∂P, 0 ≤ F ω ∧ F ω ≤ 1) :
    weightedMean P B A ρ π F = ∫ u, ∫ ω, F ω * lik u (evid B A ρ 1 ω) ∂P ∂π := by
  have : IsProbabilityMeasure P := h.independent.isProbabilityMeasure
  have hZ : Measurable (evid B A ρ 1) := measurable_evid h ρ 1
  have e : weightedMean P B A ρ π F = ∫ ω, ∫ u, F ω * lik u (evid B A ρ 1 ω) ∂π ∂P := by
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    exact (integral_const_mul (F ω) fun u => lik u (evid B A ρ 1 ω)).symm
  rw [e]
  refine integral_integral_swap (f := fun ω u => F ω * lik u (evid B A ρ 1 ω)) ?_
  have h1 : ∀ᵐ p : Ω × ℝ ∂(P.prod π), 0 ≤ F p.1 ∧ F p.1 ≤ 1 :=
    Measure.quasiMeasurePreserving_fst.ae hF1
  have h2 : ∀ᵐ p : Ω × ℝ ∂(P.prod π), amp D p.2 ≤ b := Measure.quasiMeasurePreserving_snd.ae hb
  have a1 : AEStronglyMeasurable (fun p : Ω × ℝ => F p.1) (P.prod π) := hF.comp_fst
  have a2 : AEStronglyMeasurable (fun p : Ω × ℝ => lik p.2 (evid B A ρ 1 p.1)) (P.prod π) := by
    have m1 : Measurable fun p : Ω × ℝ => evid B A ρ 1 p.1 := hZ.comp measurable_fst
    have m2 : Measurable fun p : Ω × ℝ => ((p.2, evid B A ρ 1 p.1) : ℝ × (Fin D → ℝ)) :=
      measurable_snd.prodMk m1
    have m3 : Measurable fun p : ℝ × (Fin D → ℝ) => lik p.1 p.2 := continuous_lik.measurable
    have m4 := m3.comp m2
    exact m4.aestronglyMeasurable
  have hc : Integrable (fun ω => ch b (evid B A ρ 1 ω)) P :=
    (memLp_ch_evid h ρ 1 b (p := 1) ENNReal.one_ne_top).integrable le_rfl
  have hbd : Integrable (fun p : Ω × ℝ => ch b (evid B A ρ 1 p.1)) (P.prod π) := hc.comp_fst π
  have a3 : Integrable (fun p : Ω × ℝ => F p.1 * lik p.2 (evid B A ρ 1 p.1)) (P.prod π) := by
    refine hbd.mono (a1.mul a2) ?_
    filter_upwards [h1, h2] with p h3 h4
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h3.1 (lik_pos _ _).le),
      abs_of_pos (ch_pos _ _)]
    exact (mul_le_of_le_one_left (lik_pos _ _).le h3.2).trans (lik_le h4 _)
  exact a3

theorem weightedMean_dirac (ρ u : ℝ) (F : Ω → ℝ) :
    weightedMean P B A ρ (Measure.dirac u) F = ∫ ω, F ω * lik u (evid B A ρ 1 ω) ∂P := by
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  exact congrArg (F ω * ·) (likMix_dirac u (evid B A ρ 1 ω))

/-- The weights depend continuously on the strength in mean. -/
theorem tendsto_lik_sub (ρ : ℝ) (t : ℝ≥0) (u₀ : ℝ) :
    Tendsto (fun u => ∫ ω, |lik u (evid B A ρ t ω) - lik u₀ (evid B A ρ t ω)| ∂P) (𝓝 u₀) (𝓝 0) := by
  have : IsProbabilityMeasure P := h.independent.isProbabilityMeasure
  have hZ : Measurable (evid B A ρ t) := measurable_evid h ρ t
  have hl : ∀ u, Measurable fun ω => lik u (evid B A ρ t ω) := fun u =>
    (continuous_lik.comp (Continuous.prodMk_right u)).measurable.comp hZ
  have h0 : ∫ ω, |lik u₀ (evid B A ρ t ω) - lik u₀ (evid B A ρ t ω)| ∂P = 0 := by simp
  rw [← h0]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun ω => 2 * ch (amp D (u₀ + 1)) (evid B A ρ t ω)) ?_ ?_
    (((memLp_ch_evid h ρ t _ (p := 1) (by simp)).integrable le_rfl).const_mul 2) ?_
  · exact Eventually.of_forall fun u => ((hl u).sub (hl u₀)).norm.aestronglyMeasurable
  · filter_upwards [Iic_mem_nhds (show u₀ < u₀ + 1 by linarith)] with u hu
    refine Eventually.of_forall fun ω => ?_
    rw [Real.norm_eq_abs, abs_abs]
    have h1 := lik_le (amp_mono (D := D) (show u ≤ u₀ + 1 from hu)) (evid B A ρ t ω)
    have h2 := lik_le (amp_mono (D := D) (show u₀ ≤ u₀ + 1 by linarith)) (evid B A ρ t ω)
    have h3 := lik_pos u (evid B A ρ t ω)
    have h4 := lik_pos u₀ (evid B A ρ t ω)
    rw [abs_le]; constructor <;> linarith
  · refine Eventually.of_forall fun ω => ?_
    have h1 : Continuous fun u => |lik u (evid B A ρ t ω) - lik u₀ (evid B A ρ t ω)| :=
      ((continuous_lik.comp (Continuous.prodMk_left _)).sub continuous_const).abs
    exact h1.tendsto u₀

end Evidence

end MartingalePowerUnknownTickSizesSynthesis
