/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module


public import MartingalePowerUnknownTickSizesSynthesis.GrowLR
public import MartingalePowerUnknownTickSizesSynthesis.BrownianExistence
public import MartingalePowerUnknownTickSizesSynthesis.Incr

/-!
# The growing-memory likelihood ratio, uniformly in the strength
-/

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace MartingalePowerUnknownTickSizesSynthesis

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators Classical NNReal ENNReal

/-- The limiting weight with growing memory. -/
def gℓ (u : ℝ) (z : Fin 1 → ℝ) : ℝ := Real.exp (u * z 0 - u ^ 2 / 2)

theorem gℓ_wgt {K : Set ℝ} (hK : IsCompact K) : Wgt K gℓ where
  cont := by unfold gℓ; fun_prop
  nonneg _ _ := (Real.exp_pos _).le
  growth := by
    obtain ⟨b, hb⟩ := hK.isBounded.exists_norm_le
    refine ⟨1, max b 0, zero_le_one, le_max_right _ _, fun u hu z => ?_⟩
    rw [gℓ, abs_of_pos (Real.exp_pos _), one_mul, Fin.sum_univ_one, Real.exp_le_exp]
    have h1 : |u| ≤ max b 0 := (hb u hu).trans (le_max_left _ _)
    have h2 : u * z 0 ≤ max b 0 * |z 0| :=
      (le_abs_self _).trans (by rw [abs_mul]; gcongr)
    nlinarith [sq_nonneg u]

theorem Wgt.sq {D : ℕ} {K : Set ℝ} {ℓ : ℝ → (Fin D → ℝ) → ℝ} (h : Wgt K ℓ) :
    Wgt K fun u z => ℓ u z ^ 2 where
  cont := h.cont.pow 2
  nonneg _ _ := sq_nonneg _
  growth := by
    obtain ⟨C, M, hC, hM, hb⟩ := h.growth
    refine ⟨C ^ 2, 2 * M, sq_nonneg _, by positivity, fun u hu z => ?_⟩
    rw [abs_pow]
    refine (pow_le_pow_left₀ (abs_nonneg _) (hb u hu z) 2).trans (le_of_eq ?_)
    rw [mul_pow, ← Real.exp_nat_mul]; push_cast; ring_nf

section
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {B A : Fin 1 → ℝ≥0 → Ω → ℝ}

theorem integral_gℓ (h : IsBrownianFamily (Sum.elim B A) P) {ρ : ℝ} (hρ : ρ ^ 2 ≤ 1) (u : ℝ) :
    ∫ ω, gℓ u (evid B A ρ 1 ω) ∂P = 1 ∧
      ∫ ω, gℓ u (evid B A ρ 1 ω) ^ 2 ∂P = Real.exp (u ^ 2) := by
  have hs : √(1 - ρ ^ 2) * √(1 - ρ ^ 2) = 1 - ρ ^ 2 := Real.mul_self_sqrt (by linarith)
  have key : ∀ v : ℝ, ∫ ω, Real.exp (v * evid B A ρ 1 ω 0) ∂P = Real.exp (v ^ 2 / 2) := fun v => by
    have h1 := integral_exp_lin h [(v * ρ, Sum.inl 0, 1), (v * √(1 - ρ ^ 2), Sum.inr 0, 1)]
    have e1 : ∀ ω, lin (Sum.elim B A) [(v * ρ, Sum.inl 0, 1), (v * √(1 - ρ ^ 2), Sum.inr 0, 1)] ω =
        v * evid B A ρ 1 ω 0 := fun ω => by simp [evid]; ring
    have e2 : covC (ι := Fin 1 ⊕ Fin 1) [(v * ρ, Sum.inl 0, 1), (v * √(1 - ρ ^ 2), Sum.inr 0, 1)]
        [(v * ρ, Sum.inl 0, 1), (v * √(1 - ρ ^ 2), Sum.inr 0, 1)] = v ^ 2 := by
      simp [covC]
      linear_combination v ^ 2 * hs
    simp only [e1, e2] at h1
    exact h1
  constructor
  · have e : ∀ ω, gℓ u (evid B A ρ 1 ω) = Real.exp (-(u ^ 2 / 2)) * Real.exp (u * evid B A ρ 1 ω 0) :=
      fun ω => by rw [gℓ, ← Real.exp_add]; congr 1; ring
    simp only [e]
    rw [integral_const_mul, key, ← Real.exp_add]; simp
  · have e : ∀ ω, gℓ u (evid B A ρ 1 ω) ^ 2 =
        Real.exp (-(u ^ 2)) * Real.exp (2 * u * evid B A ρ 1 ω 0) :=
      fun ω => by rw [gℓ, ← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
    simp only [e]
    rw [integral_const_mul, key, ← Real.exp_add]; congr 1; ring

end

variable {R : Finset ℝ} {ms ns : ℕ → ℕ}

theorem exists_fullLaw (hcard : 2 ≤ R.card) : ∃ ν : {r // r ∈ R} → ℝ, FullLaw ν := by
  have h1 : (0 : ℝ) < R.card := by exact_mod_cast (by omega : 0 < R.card)
  refine ⟨fun _ => 1 / R.card, fun _ => by positivity, ?_⟩
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
  field_simp

theorem gZ_eq (i : ℕ) (ω : Rec R (ms i) (ns i)) :
    Zd (gG ms ns) i ω 0 = gZ (ms i) (ns i) (sig ω) := by
  unfold Zd gZ
  refine Finset.sum_congr rfl fun t ht => ?_
  have ht' : t < ns i := Finset.mem_range.1 ht
  have : atk (fun _ _ e => sgn e.2) t ω = mS (ms i) t (sig ω) := by
    unfold atk
    rw [dite_eq_left ht']
    exact (mS_sig ω ⟨t, ht'⟩).symm
  exact congrArg (gw (ms i) (ns i) t (sig ω) * ·) this

/-- **The likelihood ratio with growing memory.** It is close in mean to the exponential weight of
the evidence, uniformly over a compact set of positive strengths and over the magnitude law. -/
theorem grow_LR (h : Reg ms ns) (hR : ∀ r ∈ R, 0 < r) (hcard : 2 ≤ R.card) {K : Set ℝ}
    (hK : IsCompact K) (hpos : ∀ u ∈ K, 0 < u) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ i in atTop, ∀ ν : {r // r ∈ R} → ℝ, IsLaw ν → ∀ u ∈ K,
      E0 ν (fun ω : Rec R (ms i) (ns i) => |LR (signal (ms i) (ns i) u) ω -
        gℓ u (Zd (gG ms ns) i ω)|) ≤ η := by
  obtain ⟨ν₀, hν₀⟩ := exists_fullLaw hcard
  obtain ⟨Ω, mΩ, P, _, B, A, hW⟩ := exists_brownianPair.{0} 1
  have hρ := ratio_mem_Ioo R hR hcard ν₀ hν₀
  have hρ2 : ratio ν₀ ^ 2 ≤ 1 := by nlinarith
  obtain ⟨b₀, hb₀⟩ := hK.isBounded.exists_norm_le
  set b := max b₀ 0 with hb
  have hb0 : 0 ≤ b := le_max_right _ _
  have hbK : ∀ u ∈ K, u ≤ b := fun u hu =>
    (le_abs_self u).trans ((hb₀ u hu).trans (le_max_left _ _))
  have hG := gG_ok h R
  have L1 := Zd_lim hG hR hcard hν₀ hW hK (gℓ_wgt hK) (ε := η / 2) (by positivity)
  have L2 := Zd_lim hG hR hcard hν₀ hW hK (gℓ_wgt hK).sq (ε := 1) one_pos
  obtain ⟨w, hw, hw2⟩ := drp_small h
  -- the errors
  set r1 : ℕ → ℝ := fun i => (ms i : ℝ) ^ 4 / ns i with hr1
  set r2 : ℕ → ℝ := fun i => √((1 / 2) ^ ms i) with hr2
  set r3 : ℕ → ℝ := fun i => 1 / √(pairs (ms i) (ns i)) with hr3
  have l1 : Tendsto r1 atTop (𝓝 0) := h.m_lim
  have l2 : Tendsto r2 atTop (𝓝 0) := h.d_lim
  have l3 : Tendsto r3 atTop (𝓝 0) := h.h_lim
  set l : ℕ → ℝ := fun i => lnE (r1 i) (r2 i) (r3 i) with hl
  have l4 : Tendsto l atTop (𝓝 0) := h.lnE_lim
  set ξ : ℕ → ℝ := fun i => (128 + 32 * r1 i) * r3 i + 2560 * (1 + r1 i) * r2 i with hξ
  have l5 : Tendsto ξ atTop (𝓝 0) := by
    have := (((l1.const_mul 32).const_add 128).mul l3).add
      (((l1.const_add 1).const_mul 2560).mul l2)
    convert this using 2; simp
  set th : ℕ → ℝ := fun i => √(b * r3 i) with hth
  have l6 : Tendsto th atTop (𝓝 0) := by
    have := (l3.const_mul b).sqrt
    convert this using 2; simp
  set e : ℕ → ℝ := fun i => √(2 * b ^ 2 * w i + 2 * (32 * b ^ 3 * ξ i +
    8 * b ^ 4 * (1 + l i) * r3 i ^ 2)) + 4 * b ^ 2 * l i + 7 * th i * b ^ 2 with he
  have l7 : Tendsto e atTop (𝓝 0) := by
    have a1 := ((hw.const_mul (2 * b ^ 2)).add (((l5.const_mul (32 * b ^ 3)).add
      (((l4.const_add 1).const_mul (8 * b ^ 4)).mul (l3.pow 2))).const_mul 2)).sqrt
    have := (a1.add (l4.const_mul (4 * b ^ 2))).add ((l6.const_mul 7).mul_const (b ^ 2))
    convert this using 2; simp
  set C := Real.exp (b ^ 2) + 1 with hC
  have l8 : Tendsto (fun i => 2 * (√C * √(e i))) atTop (𝓝 0) := by
    have := (l7.sqrt.const_mul (√C)).const_mul 2
    convert this using 2; simp
  filter_upwards [L1, L2, hw2, h.ev, l6.eventually_le_const (show (0 : ℝ) < 1 / 2 by norm_num),
    l8.eventually_le_const (show 0 < η / 2 by positivity)] with i i1 i2 i3 i4 i5 i6 ν hν u hu
  have hH : 0 < pairs (ms i) (ns i) := pairs_pos i4.2
  have hu0 := hpos u hu
  set θ := signal (ms i) (ns i) u with hθ
  have hθ0 : 0 ≤ θ := Real.sqrt_nonneg _
  have hθt : θ ≤ th i := by
    simp only [hθ, signal, hth, hr3, mul_one_div]
    gcongr; exact hbK u hu
  have hθ1 : θ ≤ 1 / 2 := hθt.trans i5
  have hs0 : 0 < √(pairs (ms i) (ns i)) := Real.sqrt_pos.2 hH
  have hθu : u = θ ^ 2 * √(pairs (ms i) (ns i)) := by
    rw [hθ, signal, Real.sq_sqrt (by positivity)]; field_simp
  have hθu2 : u ^ 2 = θ ^ 4 * pairs (ms i) (ns i) := by
    nth_rw 1 [hθu]; rw [mul_pow, Real.sq_sqrt hH.le]; ring
  have eℓ : ∀ ω : Rec R (ms i) (ns i), gℓ u (Zd (gG ms ns) i ω) =
      Real.exp (u * gZ (ms i) (ns i) (sig ω) - u ^ 2 / 2) := fun ω => by rw [gℓ, gZ_eq]
  have j1 : E0 ν (fun ω : Rec R (ms i) (ns i) => gℓ u (Zd (gG ms ns) i ω)) =
      E0 ν₀ fun ω : Rec R (ms i) (ns i) => gℓ u (Zd (gG ms ns) i ω) := by
    simp only [eℓ]
    exact E0_sig_eq hν hν₀.isLaw fun x => Real.exp (u * gZ (ms i) (ns i) x - u ^ 2 / 2)
  have j2 : E0 ν (fun ω : Rec R (ms i) (ns i) => gℓ u (Zd (gG ms ns) i ω) ^ 2) =
      E0 ν₀ fun ω : Rec R (ms i) (ns i) => gℓ u (Zd (gG ms ns) i ω) ^ 2 := by
    simp only [eℓ]
    exact E0_sig_eq hν hν₀.isLaw fun x => Real.exp (u * gZ (ms i) (ns i) x - u ^ 2 / 2) ^ 2
  have k1 := (abs_lt.1 (i1 u hu)).1
  have k2 := (abs_lt.1 (i2 u hu)).2
  obtain ⟨g1, g2⟩ := integral_gℓ hW hρ2 u
  rw [g1] at k1
  rw [g2] at k2
  change -(η / 2) < E0 ν₀ (fun ω : Rec R (ms i) (ns i) => gℓ u (Zd (gG ms ns) i ω)) - 1 at k1
  change E0 ν₀ (fun ω : Rec R (ms i) (ns i) => gℓ u (Zd (gG ms ns) i ω) ^ 2) - _ < 1 at k2
  rw [← j1] at k1
  rw [← j2] at k2
  have k3 : E0 ν (fun ω : Rec R (ms i) (ns i) => gℓ u (Zd (gG ms ns) i ω) ^ 2) ≤ C := by
    have : Real.exp (u ^ 2) ≤ Real.exp (b ^ 2) :=
      Real.exp_le_exp.2 (pow_le_pow_left₀ hu0.le (hbK u hu) 2)
    linarith
  have hl2 := count_lln (R := R) i4.1 i4.2 hν (le_refl (ns i))
  rw [← pairs_eq] at hl2
  have k4 : E0 ν (fun ω : Rec R (ms i) (ns i) => Ex (ms i) (ns i) θ u (sig ω)) ≤ e i := by
    refine (E0_Ex hν hθ0 hθ1 hH hθu (hbK u hu) (i3 hν) hl2
      (count_four (R := R) i4.1 i4.2 hν)).trans ?_
    simp only [he]
    gcongr
  have k5 := E0_dist_le hν (L := fun ω : Rec R (ms i) (ns i) => LR θ ω)
    (ℓ := fun ω => gℓ u (Zd (gG ms ns) i ω)) (e := fun ω => Ex (ms i) (ns i) θ u (sig ω))
    (fun ω => (Real.exp_pos _).le) (fun ω => Ex_nonneg hθ0 hH _) (E0_LR hν θ)
    (fun ω => by
      simp only [eℓ]
      exact LR_lower hθ0 hθ1 hH hθu2 ω)
  refine k5.trans ?_
  have k6 : 2 * (√(E0 ν fun ω : Rec R (ms i) (ns i) => gℓ u (Zd (gG ms ns) i ω) ^ 2) *
      √(E0 ν fun ω : Rec R (ms i) (ns i) => Ex (ms i) (ns i) θ u (sig ω))) ≤ 2 * (√C * √(e i)) := by
    gcongr
  linarith

end MartingalePowerUnknownTickSizesSynthesis
