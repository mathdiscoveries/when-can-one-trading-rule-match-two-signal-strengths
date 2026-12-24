/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module


public import MartingalePowerUnknownTickSizesSynthesis.GrowUnif
public import MartingalePowerUnknownTickSizesSynthesis.GapIndep
public import MartingalePowerUnknownTickSizesSynthesis.Value

/-!
# The Brownian value of the exponential weight
-/

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace MartingalePowerUnknownTickSizesSynthesis

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators Classical NNReal ENNReal

/-- The Gaussian mean of a threshold against an exponential weight. -/
theorem integral_thr_exp {α : ℝ} (hα : 0 < α ∧ α < 1) (v : ℝ) :
    ∫ x, thr α x * Real.exp (v * x - v ^ 2 / 2) ∂γ = Phi (PhiInv α + v) := by
  rw [integral_gaussianReal_eq_integral_smul (by norm_num)]
  have e : ∀ x : ℝ, gaussianPDFReal 0 1 x • (thr α x * Real.exp (v * x - v ^ 2 / 2)) =
      gaussianPDFReal 0 1 (x - v) • (Set.Ioi (cut α - v)).indicator 1 (x - v) := fun x => by
    rw [thr_eq hα.1 hα.2]
    have h1 : gaussianPDFReal 0 1 x * Real.exp (v * x - v ^ 2 / 2) = gaussianPDFReal 0 1 (x - v) := by
      simp only [gaussianPDFReal, NNReal.coe_one, mul_assoc, ← Real.exp_add]
      congr 2; ring
    by_cases h2 : cut α < x
    · rw [ite_eq_left h2, Set.indicator_of_mem (by simpa using h2)]
      simp [h1]
    · rw [ite_eq_right h2, Set.indicator_of_notMem (by simpa using h2)]
      simp
  simp only [e]
  rw [integral_sub_right_eq_self (fun x => gaussianPDFReal 0 1 x •
    (Set.Ioi (cut α - v)).indicator (1 : ℝ → ℝ) x) v,
    ← integral_gaussianReal_eq_integral_smul (by norm_num), integral_indicator_one measurableSet_Ioi,
    real_Ioi, ← Phi_neg, PhiInv_eq_neg_cut hα.1 hα.2]
  congr 1; ring

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {B A : Fin 1 → ℝ≥0 → Ω → ℝ}

/-- The threshold decision on the first motion. It does not depend on the strength. -/
def gF (B : Fin 1 → ℝ≥0 → Ω → ℝ) (α : ℝ) (ω : Ω) : ℝ := thr α (B 0 1 ω - B 0 0 ω)

variable (h : IsBrownianFamily (Sum.elim B A) P) {α : ℝ} (hα : 0 < α ∧ α < 1)
include h hα

theorem gF_payoff : IsBrownianPayoff P B A α (gF B α) := by
  have hP : IsProbabilityMeasure P := h.independent.isProbabilityMeasure
  have h1 := splice_thr h (payoff_const h ⟨hα.1.le, hα.2.le⟩) (s := 0) one_pos
    (e := fun _ => 1) (by simp) (E := Set.univ) MeasurableSet.univ
  have h2 : (fun ω => α + Set.univ.indicator 1 ω * (Yt P B A 0 (fun _ => α) (fun _ => 1) ω - α)) =
      gF B α := by
    funext ω
    rw [Set.indicator_univ]
    have : cm P B A 0 (fun _ => α) ω = α := by
      unfold cm; rw [condExp_const (h.past_le 0)]
    simp only [Yt, this, dB_eq, gF]
    simp
  rwa [h2] at h1

/-- The value of the threshold decision, and its optimality. -/
theorem gF_value {ρ : ℝ} (hρ : 0 < ρ ∧ ρ < 1) :
    (∀ u, ∫ ω, gF B α ω * gℓ u (evid B A ρ 1 ω) ∂P = Phi (PhiInv α + ρ * u)) ∧
    ∀ u, 0 < u → IsGLB (dualSet P B A α fun ω => gℓ u (evid B A ρ 1 ω)) (Phi (PhiInv α + ρ * u)) := by
  have hP : IsProbabilityMeasure P := h.independent.isProbabilityMeasure
  have hF := gF_payoff h hα
  set σ := √(1 - ρ ^ 2) with hσ
  have hσ2 : σ * σ = 1 - ρ ^ 2 := Real.mul_self_sqrt (by nlinarith [hρ.1, hρ.2])
  set X : Ω → ℝ := fun ω => B 0 1 ω - B 0 0 ω with hX
  set Y : Ω → ℝ := fun ω => A 0 1 ω - A 0 0 ω with hY
  have hz : ∀ᵐ ω ∂P, B 0 0 ω = 0 ∧ A 0 0 ω = 0 := by
    filter_upwards [(h.brownian (Sum.inl 0)).toIsPreBrownianReal.eval_zero_ae_eq_zero,
      (h.brownian (Sum.inr 0)).toIsPreBrownianReal.eval_zero_ae_eq_zero] with ω h1 h2
    exact ⟨h1, h2⟩
  set bX : ℝ → ℝ → ℝ := fun u x => Real.exp ((ρ * u) * x - (ρ * u) ^ 2 / 2) with hbX
  set bY : ℝ → ℝ → ℝ := fun u y => Real.exp ((σ * u) * y - (σ * u) ^ 2 / 2) with hbY
  have hℓ : ∀ u, ∀ᵐ ω ∂P, gℓ u (evid B A ρ 1 ω) = bX u (X ω) * bY u (Y ω) := fun u => by
    filter_upwards [hz] with ω hω
    simp only [gℓ, evid, hbX, hbY, hX, hY, hω.1, hω.2, sub_zero, ← hσ]
    rw [← Real.exp_add]
    congr 1
    linear_combination (u ^ 2 / 2) * hσ2
  have cX : ∀ a : ℝ, ∀ ω, lin (Sum.elim B A) (sinc a (Sum.inl 0) 0 1) ω = a * X ω := fun a ω => by
    rw [lin_sinc]; rfl
  have cY : ∀ a : ℝ, ∀ ω, lin (Sum.elim B A) (sinc a (Sum.inr 0) 0 1) ω = a * Y ω := fun a ω => by
    rw [lin_sinc]; rfl
  have vv : ∀ (a : ℝ) (i : Fin 1 ⊕ Fin 1), covC (sinc a i 0 1) (sinc a i 0 1) = a ^ 2 := fun a i => by
    rw [covC_sinc_self a a i zero_le_one]; simp; ring
  have hXm : Measurable X := by
    have := h.measurable_lin (sinc 1 (Sum.inl 0) 0 1)
    have e : lin (Sum.elim B A) (sinc 1 (Sum.inl 0) 0 1) = X :=
      funext fun ω => by rw [cX, one_mul]
    rwa [e] at this
  have hYm : Measurable Y := by
    have := h.measurable_lin (sinc 1 (Sum.inr 0) 0 1)
    have e : lin (Sum.elim B A) (sinc 1 (Sum.inr 0) 0 1) = Y :=
      funext fun ω => by rw [cY, one_mul]
    rwa [e] at this
  have hXY : IndepFun X Y P := by
    have h1 := h.indep_of_cov (S := Unit) (T := Unit) (fun _ => sinc 1 (Sum.inl 0) 0 1)
      (fun _ => sinc 1 (Sum.inr 0) 0 1) fun _ _ => covC_sinc_ne 1 1 (by simp) 0 1
    have h2 := h1.comp (measurable_pi_apply ()) (measurable_pi_apply ())
    have e1 : ((fun f : Unit → ℝ => f ()) ∘ fun ω _ => lin (Sum.elim B A) (sinc 1 (Sum.inl 0) 0 1) ω)
        = X := by funext ω; simp only [Function.comp, cX, one_mul]
    have e2 : ((fun f : Unit → ℝ => f ()) ∘ fun ω _ => lin (Sum.elim B A) (sinc 1 (Sum.inr 0) 0 1) ω)
        = Y := by funext ω; simp only [Function.comp, cY, one_mul]
    rwa [e1, e2] at h2
  have hbYm : ∀ u, Measurable (bY u) := fun u => by simp only [hbY]; fun_prop
  have hbXm : ∀ u, Measurable (bX u) := fun u => by simp only [hbX]; fun_prop
  have hthr : Measurable (thr α) := measurable_thr.comp (measurable_const.prodMk measurable_id)
  have hY1 : ∀ u, ∫ ω, bY u (Y ω) ∂P = 1 := fun u => by
    have h1 := integral_exp_lin h (sinc (σ * u) (Sum.inr 0) 0 1)
    simp only [cY, vv] at h1
    have e : ∀ ω, bY u (Y ω) = Real.exp (-((σ * u) ^ 2 / 2)) * Real.exp (σ * u * Y ω) := fun ω => by
      simp only [hbY]; rw [← Real.exp_add]; congr 1; ring
    simp only [e]
    rw [integral_const_mul, h1, ← Real.exp_add]; simp
  have val : ∀ u, ∫ ω, gF B α ω * gℓ u (evid B A ρ 1 ω) ∂P = Phi (PhiInv α + ρ * u) := fun u => by
    have h1 : ∫ ω, gF B α ω * gℓ u (evid B A ρ 1 ω) ∂P =
        ∫ ω, (thr α (X ω) * bX u (X ω)) * bY u (Y ω) ∂P := by
      refine integral_congr_ae ?_
      filter_upwards [hℓ u] with ω hω
      rw [hω]; simp only [gF, hX]; ring
    have h5 := (hXY.comp (hthr.mul (hbXm u)) (hbYm u)).integral_fun_mul_eq_mul_integral
      ((hthr.mul (hbXm u)).comp hXm).aestronglyMeasurable ((hbYm u).comp hYm).aestronglyMeasurable
    change ∫ ω, (thr α (X ω) * bX u (X ω)) * bY u (Y ω) ∂P =
      (∫ ω, thr α (X ω) * bX u (X ω) ∂P) * ∫ ω, bY u (Y ω) ∂P at h5
    rw [h1, h5, hY1, mul_one]
    have h2 := h.integral_comp_lin (sinc 1 (Sum.inl 0) 0 1) (f := fun x => thr α x * bX u x)
      (hthr.mul (hbXm u)).stronglyMeasurable
    simp only [cX, vv, one_mul, one_pow, Real.sqrt_one] at h2
    rw [h2]
    exact integral_thr_exp hα (ρ * u)
  refine ⟨val, fun u hu => ?_⟩
  set v := ρ * u with hv
  have hv0 : 0 < v := mul_pos hρ.1 hu
  have hℓ2 : MemLp (fun ω => gℓ u (evid B A ρ 1 ω)) 2 P :=
    ((gℓ_wgt (isCompact_singleton (x := u))).test ρ).memLp h (Set.mem_singleton u)
      ENNReal.ofNat_ne_top
  constructor
  · rintro _ ⟨q, G, hG, rfl⟩
    have := weak_duality h q hF hℓ2 hG
    rw [val] at this
    unfold pp at this
    linarith
  · intro z hz'
    refine hz' ?_
    set c := cut α with hc
    set q := Real.exp (v * c - v ^ 2 / 2) with hq
    have hYL : MemLp (fun ω => bY u (Y ω)) 2 P := by
      have h1 := (h.memLp_exp (sinc (σ * u) (Sum.inr 0) 0 1) (p := 2) ENNReal.ofNat_ne_top).const_mul
        (Real.exp (-((σ * u) ^ 2 / 2)))
      refine (memLp_congr_ae (Eventually.of_forall fun ω => ?_)).1 h1
      simp only [cY, hbY]; rw [← Real.exp_add]; congr 1; ring
    have hYf : Measurable[fut (Sum.elim B A) (Set.range Sum.inr) 0] Y :=
      measurable_fut (W := Sum.elim B A) (S := Set.range Sum.inr) (i := Sum.inr 0) (Set.mem_range_self 0) le_rfl
        zero_le_one
    have hYp : Measurable[past (Sum.elim B A) 1] Y :=
      (measurable_past (W := Sum.elim B A) (Sum.inr 0) le_rfl).sub
        (measurable_past (W := Sum.elim B A) (Sum.inr 0) zero_le_one)
    have hG : AInt P B A fun ω => q * (bY u (Y ω) - 1) :=
      isInt_past_mul_fut h (zero_le_one) (H := fun _ => q) (Q := fun ω => bY u (Y ω) - 1)
        measurable_const (C := |q|) (fun _ => le_rfl) (((hbYm u).comp hYf).sub_const 1)
        (((hbYm u).comp hYp).sub_const 1) (hYL.sub (memLp_const 1)) (by
          rw [integral_sub (hYL.integrable (by norm_num)) (integrable_const _), hY1]; simp)
    refine ⟨q, _, hG, ?_⟩
    have hFL : MemLp (gF B α) 2 P := hF.memLp h
    have e1 : ∫ ω, max (gℓ u (evid B A ρ 1 ω) - q - q * (bY u (Y ω) - 1)) 0 ∂P =
        ∫ ω, (gF B α ω * gℓ u (evid B A ρ 1 ω) - gF B α ω * q -
          gF B α ω * (q * (bY u (Y ω) - 1))) ∂P := by
      refine integral_congr_ae ?_
      filter_upwards [hℓ u] with ω hω
      have p1 : 0 < bY u (Y ω) := Real.exp_pos _
      have e2 : gℓ u (evid B A ρ 1 ω) - q - q * (bY u (Y ω) - 1) = (bX u (X ω) - q) * bY u (Y ω) := by
        rw [hω]; ring
      have e3 : gF B α ω * gℓ u (evid B A ρ 1 ω) - gF B α ω * q -
          gF B α ω * (q * (bY u (Y ω) - 1)) = gF B α ω * ((bX u (X ω) - q) * bY u (Y ω)) := by
        rw [← e2]; ring
      rw [e2, e3]
      change _ = thr α (X ω) * _
      rw [thr_eq hα.1 hα.2]
      by_cases hx : cut α < X ω
      · rw [ite_eq_left hx, one_mul]
        refine max_eq_left (mul_nonneg (sub_nonneg.2 ?_) p1.le)
        exact Real.exp_le_exp.2 (by nlinarith)
      · rw [ite_eq_right hx, zero_mul]
        refine max_eq_right (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 ?_) p1.le)
        exact Real.exp_le_exp.2 (by nlinarith [not_lt.1 hx])
    have i1 := integrable_mul' hFL hℓ2
    have i2 : Integrable (fun ω => gF B α ω * q) P := (hFL.integrable (by norm_num)).mul_const q
    have i3 := integrable_mul' hFL hG.1
    have i4 : Integrable (fun ω => gF B α ω * gℓ u (evid B A ρ 1 ω) - gF B α ω * q) P := i1.sub i2
    rw [e1, integral_sub i4 i3, integral_sub i1 i2, val, integral_mul_const,
      ((payoff_iff h).1 hF).2.2.1, hF.integral_mul_A h hG]
    ring

end MartingalePowerUnknownTickSizesSynthesis
