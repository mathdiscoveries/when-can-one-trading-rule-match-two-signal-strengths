/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Topology.UniformSpace.UniformApproximation
public import Mathlib.Topology.UniformSpace.UniformConvergence

/-!
# A continuous version by dyadic interpolation

Let every `x_t` be measurable and let `E |x_t - x_s|⁴ ≤ C |t - s|²` for `0 ≤ s ≤ t ≤ 1`, with
`C ≥ 0`. Then the linear interpolations of `x_t - x_0` on the dyadic grids converge uniformly,
almost surely. The limit is a process with continuous paths that agrees with `x_t - x_0` almost
surely at each `t ∈ [0, 1]`.
-/

@[expose] public section

noncomputable section

namespace MartingalePowerUnknownTickSizesSynthesis

open MeasureTheory Filter Topology
open scoped ENNReal

/-- The clamp of a real number to `[0, 1]`. -/
def clamp (r : ℝ) : ℝ := max 0 (min 1 r)

theorem continuous_clamp : Continuous clamp := by unfold clamp; fun_prop
theorem clamp_nonneg (r : ℝ) : 0 ≤ clamp r := le_max_left _ _
theorem clamp_le_one (r : ℝ) : clamp r ≤ 1 := by unfold clamp; simp
theorem clamp_mono {r s : ℝ} (h : r ≤ s) : clamp r ≤ clamp s := by unfold clamp; gcongr
theorem clamp_of_nonpos {r : ℝ} (h : r ≤ 0) : clamp r = 0 := by
  unfold clamp; rw [min_eq_right (by linarith), max_eq_left h]
theorem clamp_of_one_le {r : ℝ} (h : 1 ≤ r) : clamp r = 1 := by
  unfold clamp; rw [min_eq_left h, max_eq_right zero_le_one]
theorem clamp_of_mem {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) : clamp r = r := by
  unfold clamp; rw [min_eq_right h1, max_eq_right h0]
theorem clamp_le_two_mul (r : ℝ) : clamp r ≤ clamp (2 * r) := by
  rcases le_total r 0 with h | h
  · rw [clamp_of_nonpos h]; exact clamp_nonneg _
  · exact clamp_mono (by linarith)
theorem clamp_two_mul_sub_le (r : ℝ) : clamp (2 * r - 1) ≤ clamp r := by
  rcases le_total r 1 with h | h
  · exact clamp_mono (by linarith)
  · rw [clamp_of_one_le h]; exact clamp_le_one _

theorem sum_range_two_mul (f : ℕ → ℝ) (N : ℕ) :
    ∑ i ∈ Finset.range (2 * N), f i = ∑ k ∈ Finset.range N, (f (2 * k) + f (2 * k + 1)) := by
  induction N with
  | zero => simp
  | succ N ih => rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ]; ring

/-- The dyadic increment. -/
def dyInc (x : ℝ → ℝ) (n k : ℕ) : ℝ := x ((k + 1 : ℕ) / 2 ^ n) - x ((k : ℕ) / 2 ^ n)

/-- The dyadic interpolation, started at zero. -/
def dyInterp (x : ℝ → ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (2 ^ n), dyInc x n k * clamp (2 ^ n * t - k)

theorem continuous_dyInterp (x : ℝ → ℝ) (n : ℕ) : Continuous (dyInterp x n) :=
  continuous_finsetSum _ fun k _ => continuous_const.mul (continuous_clamp.comp (by fun_prop))

theorem dyInc_split (x : ℝ → ℝ) (n k : ℕ) :
    dyInc x n k = dyInc x (n + 1) (2 * k) + dyInc x (n + 1) (2 * k + 1) := by
  unfold dyInc
  have h1 : ((2 * k + 1 + 1 : ℕ) : ℝ) / 2 ^ (n + 1) = ((k + 1 : ℕ) : ℝ) / 2 ^ n := by
    push_cast; rw [pow_succ]; field_simp; ring
  have h2 : ((2 * k : ℕ) : ℝ) / 2 ^ (n + 1) = (k : ℝ) / 2 ^ n := by
    push_cast; rw [pow_succ]; field_simp
  rw [h1, h2]; ring

theorem dyInterp_step (x : ℝ → ℝ) (n : ℕ) (t β : ℝ)
    (hβ : ∀ k < 2 ^ (n + 1), |dyInc x (n + 1) k| ≤ β) :
    |dyInterp x (n + 1) t - dyInterp x n t| ≤ β := by
  have hβ0 : 0 ≤ β := (abs_nonneg _).trans (hβ 0 (by positivity))
  have e : dyInterp x (n + 1) t - dyInterp x n t = ∑ k ∈ Finset.range (2 ^ n),
      (dyInc x (n + 1) (2 * k) * (clamp (2 * (2 ^ n * t - k)) - clamp (2 ^ n * t - k)) +
       dyInc x (n + 1) (2 * k + 1) *
        (clamp (2 * (2 ^ n * t - k) - 1) - clamp (2 ^ n * t - k))) := by
    unfold dyInterp
    rw [show 2 ^ (n + 1) = 2 * 2 ^ n by ring, sum_range_two_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [dyInc_split x n k]
    have h1 : (2 : ℝ) ^ (n + 1) * t - ((2 * k : ℕ) : ℝ) = 2 * (2 ^ n * t - k) := by
      push_cast; ring
    have h2 : (2 : ℝ) ^ (n + 1) * t - ((2 * k + 1 : ℕ) : ℝ) = 2 * (2 ^ n * t - k) - 1 := by
      push_cast; ring
    rw [h1, h2]; ring
  rw [e]
  have hk : ∀ k ∈ Finset.range (2 ^ n),
      |dyInc x (n + 1) (2 * k) * (clamp (2 * (2 ^ n * t - k)) - clamp (2 ^ n * t - k)) +
       dyInc x (n + 1) (2 * k + 1) *
        (clamp (2 * (2 ^ n * t - k) - 1) - clamp (2 ^ n * t - k))| ≤
      β * (clamp (2 * (2 ^ n * t - (k : ℕ))) - clamp (2 * (2 ^ n * t - ((k + 1 : ℕ) : ℝ)))) := by
    intro k hk
    have hk' := Finset.mem_range.1 hk
    set r := 2 ^ n * t - (k : ℝ)
    have a1 := hβ (2 * k) (by rw [pow_succ]; omega)
    have a2 := hβ (2 * k + 1) (by rw [pow_succ]; omega)
    have b1 : 0 ≤ clamp (2 * r) - clamp r := sub_nonneg.2 (clamp_le_two_mul r)
    have b2 : 0 ≤ clamp r - clamp (2 * r - 1) := sub_nonneg.2 (clamp_two_mul_sub_le r)
    have b3 : clamp (2 * (2 ^ n * t - ((k + 1 : ℕ) : ℝ))) ≤ clamp (2 * r - 1) :=
      clamp_mono (by push_cast; simp only [r]; linarith)
    calc _ ≤ |dyInc x (n + 1) (2 * k)| * (clamp (2 * r) - clamp r) +
          |dyInc x (n + 1) (2 * k + 1)| * (clamp r - clamp (2 * r - 1)) := by
            refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
            · rw [abs_mul, abs_of_nonneg b1]
            · rw [abs_mul, abs_sub_comm, abs_of_nonneg b2]
      _ ≤ β * (clamp (2 * r) - clamp r) + β * (clamp r - clamp (2 * r - 1)) := by gcongr
      _ = β * (clamp (2 * r) - clamp (2 * r - 1)) := by ring
      _ ≤ _ := by gcongr
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hk).trans ?_)
  rw [← Finset.mul_sum, Finset.sum_range_sub' (fun k : ℕ => clamp (2 * (2 ^ n * t - (k : ℝ))))]
  have := clamp_nonneg (2 * (2 ^ n * t - ((2 ^ n : ℕ) : ℝ)))
  have := clamp_le_one (2 * (2 ^ n * t - ((0 : ℕ) : ℝ)))
  calc _ ≤ β * 1 := by gcongr; linarith
    _ = β := mul_one _

theorem dyInterp_eq (x : ℝ → ℝ) (n j : ℕ) (t : ℝ) (hj : j < 2 ^ n) (h1 : (j : ℝ) ≤ 2 ^ n * t)
    (h2 : 2 ^ n * t ≤ j + 1) :
    dyInterp x n t = x (j / 2 ^ n) - x 0 + dyInc x n j * (2 ^ n * t - j) := by
  have hlow : ∀ M ≤ j, ∑ k ∈ Finset.range M, dyInc x n k * clamp (2 ^ n * t - k) =
      x (M / 2 ^ n) - x 0 := by
    intro M
    induction M with
    | zero => intro _; simp
    | succ M ih =>
      intro hM
      rw [Finset.sum_range_succ, ih (by omega), clamp_of_one_le]
      · unfold dyInc; ring
      · have : ((M + 1 : ℕ) : ℝ) ≤ j := by exact_mod_cast hM
        push_cast at this; linarith
  have hhigh : ∀ d, ∑ k ∈ Finset.range (j + 1 + d), dyInc x n k * clamp (2 ^ n * t - k) =
      ∑ k ∈ Finset.range (j + 1), dyInc x n k * clamp (2 ^ n * t - k) := by
    intro d
    induction d with
    | zero => rfl
    | succ d ih =>
      rw [← add_assoc, Finset.sum_range_succ, ih, clamp_of_nonpos, mul_zero, add_zero]
      push_cast
      have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
      linarith
  unfold dyInterp
  rw [show 2 ^ n = j + 1 + (2 ^ n - (j + 1)) by omega, hhigh, Finset.sum_range_succ, hlow j le_rfl,
    clamp_of_mem (by linarith) (by linarith)]

section Probability

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Summable fourth moments force almost sure convergence to zero. -/
theorem ae_tendsto_zero_of_fourth {z : ℕ → Ω → ℝ} (hz : ∀ n, Measurable (z n))
    (h : ∑' n, ∫⁻ ω, ENNReal.ofReal (z n ω ^ 4) ∂P ≠ ∞) :
    ∀ᵐ ω ∂P, Tendsto (fun n => z n ω) atTop (𝓝 0) := by
  have hm : ∀ n, Measurable fun ω => ENNReal.ofReal (z n ω ^ 4) := fun n =>
    ((hz n).pow_const 4).ennreal_ofReal
  rw [← lintegral_tsum fun n => (hm n).aemeasurable] at h
  filter_upwards [ae_lt_top (Measurable.tsum hm) h] with ω hω
  have h1 := ENNReal.tendsto_atTop_zero_of_tsum_ne_top hω.ne
  have h2 : Tendsto (fun n => z n ω ^ 4) atTop (𝓝 0) := by
    have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h1
    refine this.congr fun n => ?_
    simp [ENNReal.toReal_ofReal (show 0 ≤ z n ω ^ 4 by positivity)]
  rw [tendsto_zero_iff_abs_tendsto_zero]
  have hs : Tendsto (fun x : ℝ => √x) (𝓝 0) (𝓝 0) := by
    simpa using Real.continuous_sqrt.tendsto 0
  have h3 := hs.comp (hs.comp h2)
  refine h3.congr fun n => ?_
  simp only [Function.comp_apply]
  rw [show z n ω ^ 4 = (z n ω ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity), Real.sqrt_sq_eq_abs]

theorem abs_le_add_fourth (d : ℝ) {c : ℝ} (hc : 0 < c) : |d| ≤ c + d ^ 4 / c ^ 3 := by
  rcases le_total |d| c with h | h
  · have : 0 ≤ d ^ 4 / c ^ 3 := by positivity
    linarith
  · have : |d| ≤ d ^ 4 / c ^ 3 := by
      rw [le_div_iff₀ (by positivity)]
      calc |d| * c ^ 3 ≤ |d| * |d| ^ 3 := by gcongr
        _ = d ^ 4 := by rw [← pow_succ', show 3 + 1 = 4 from rfl, Even.pow_abs ⟨2, rfl⟩]
    linarith

theorem exists_continuous_version (x : ℝ → Ω → ℝ) (hx : ∀ t, Measurable (x t)) (C : ℝ)
    (hC : 0 ≤ C)
    (hmom : ∀ s t, 0 ≤ s → s ≤ t → t ≤ 1 →
      ∫⁻ ω, ENNReal.ofReal ((x t ω - x s ω) ^ 4) ∂P ≤ ENNReal.ofReal (C * (t - s) ^ 2)) :
    ∃ y : ℝ → Ω → ℝ, (∀ t, Measurable (y t)) ∧ (∀ ω, Continuous fun t => y t ω) ∧
      ∀ t, 0 ≤ t → t ≤ 1 → y t =ᵐ[P] fun ω => x t ω - x 0 ω := by
  classical
  have hDm : ∀ n k, Measurable fun ω => dyInc (fun t => x t ω) n k := fun n k =>
    (hx _).sub (hx _)
  have hDmom : ∀ n k, k < 2 ^ n → ∫⁻ ω, ENNReal.ofReal (dyInc (fun t => x t ω) n k ^ 4) ∂P ≤
      ENNReal.ofReal (C * (1 / 4) ^ n) := by
    intro n k hk
    have h2 : (0 : ℝ) < 2 ^ n := by positivity
    refine (hmom _ _ (by positivity) (by gcongr; omega) ?_).trans (le_of_eq ?_)
    · rw [div_le_one h2]; exact_mod_cast hk
    · congr 2
      push_cast
      rw [show ((k : ℝ) + 1) / 2 ^ n - k / 2 ^ n = (1 / 2) ^ n by
        rw [← sub_div, add_sub_cancel_left, one_div_pow], ← pow_mul, mul_comm n 2, pow_mul]
      norm_num
  -- the weighted fourth moments of all increments at one level
  let q : ℕ → ℝ := fun n => (9 / 10) ^ n
  have hq : ∀ n, 0 < q n := fun n => by positivity
  let T : ℕ → Ω → ℝ := fun n ω =>
    (∑ k ∈ Finset.range (2 ^ n), dyInc (fun t => x t ω) n k ^ 4) / q n ^ 3
  have hT0 : ∀ n ω, 0 ≤ T n ω := fun n ω => by
    have := hq n
    exact div_nonneg (Finset.sum_nonneg fun k _ => by positivity) (by positivity)
  have hTm : ∀ n, Measurable (T n) := fun n =>
    (Finset.measurable_sum _ fun k _ => (hDm n k).pow_const 4).div_const _
  have hTi : ∀ n, ∫⁻ ω, ENNReal.ofReal (T n ω) ∂P ≤ ENNReal.ofReal (C * (500 / 729) ^ n) := by
    intro n
    have e : ∀ ω, ENNReal.ofReal (T n ω) = ENNReal.ofReal (1 / q n ^ 3) *
        ∑ k ∈ Finset.range (2 ^ n), ENNReal.ofReal (dyInc (fun t => x t ω) n k ^ 4) := by
      intro ω
      rw [← ENNReal.ofReal_sum_of_nonneg fun k _ => by positivity, ← ENNReal.ofReal_mul
        (by have := hq n; positivity)]
      congr 1
      simp only [T]; ring
    simp_rw [e]
    rw [lintegral_const_mul _ (Finset.measurable_sum _ fun k _ =>
      ((hDm n k).pow_const 4).ennreal_ofReal), lintegral_finsetSum _ fun k _ =>
      ((hDm n k).pow_const 4).ennreal_ofReal]
    calc _ ≤ ENNReal.ofReal (1 / q n ^ 3) *
          ∑ k ∈ Finset.range (2 ^ n), ENNReal.ofReal (C * (1 / 4) ^ n) := by
            gcongr with k hk
            exact hDmom n k (Finset.mem_range.1 hk)
      _ = ENNReal.ofReal (C * (500 / 729) ^ n) := by
        rw [← ENNReal.ofReal_sum_of_nonneg fun k _ => by positivity, ← ENNReal.ofReal_mul
          (by have := hq n; positivity)]
        congr 1
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        simp only [q]
        rw [← pow_mul, mul_comm n 3, pow_mul, one_div, ← inv_pow]
        push_cast
        rw [show ((9 / 10 : ℝ) ^ 3)⁻¹ ^ n * (2 ^ n * (C * (1 / 4) ^ n)) =
          C * (((9 / 10 : ℝ) ^ 3)⁻¹ ^ n * 2 ^ n * (1 / 4) ^ n) by ring, ← mul_pow, ← mul_pow]
        norm_num
  let G : Set Ω := {ω | ∑' n, ENNReal.ofReal (T n ω) < ∞}
  have hGm : MeasurableSet G :=
    measurableSet_lt (Measurable.tsum fun n => (hTm n).ennreal_ofReal) measurable_const
  have hG : ∀ᵐ ω ∂P, ω ∈ G := by
    refine ae_lt_top (Measurable.tsum fun n => (hTm n).ennreal_ofReal) ?_
    rw [lintegral_tsum fun n => (hTm n).ennreal_ofReal.aemeasurable]
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hTi)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity)
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left C)]
    exact ENNReal.ofReal_ne_top
  have hTs : ∀ ω ∈ G, Summable fun n => T n ω := by
    intro ω hω
    have := ENNReal.summable_toReal (ne_of_lt hω)
    simpa [ENNReal.toReal_ofReal (hT0 _ ω)] using this
  have hDb : ∀ n ω, ∀ k < 2 ^ n, |dyInc (fun t => x t ω) n k| ≤ q n + T n ω := by
    intro n ω k hk
    refine (abs_le_add_fourth _ (hq n)).trans ?_
    have := hq n
    simp only [T]
    gcongr
    exact Finset.single_le_sum (f := fun k => dyInc (fun t => x t ω) n k ^ 4)
      (fun k _ => by positivity) (Finset.mem_range.2 hk)
  -- interpolations, set to zero off the good event
  let p : ℕ → ℝ → Ω → ℝ := fun n t => G.indicator fun ω => dyInterp (fun t => x t ω) n t
  have hpm : ∀ n t, Measurable (p n t) := fun n t =>
    (Finset.measurable_sum _ fun k _ => (hDm n k).mul_const _).indicator hGm
  have hpc : ∀ n ω, Continuous fun t => p n t ω := by
    intro n ω
    by_cases h : ω ∈ G
    · simpa [p, h] using continuous_dyInterp (fun t => x t ω) n
    · simpa [p, h] using continuous_const
  have hstep : ∀ n t, ∀ ω ∈ G, dist (p n t ω) (p (n + 1) t ω) ≤ q (n + 1) + T (n + 1) ω := by
    intro n t ω hω
    rw [dist_comm, Real.dist_eq]
    simpa [p, hω] using dyInterp_step (fun t => x t ω) n t _ (hDb (n + 1) ω)
  have hsum : ∀ ω ∈ G, Summable fun n => q (n + 1) + T (n + 1) ω := fun ω hω =>
    (summable_nat_add_iff (f := fun n => q n + T n ω) 1).2
      ((summable_geometric_of_lt_one (r := (9 / 10 : ℝ)) (by norm_num) (by norm_num)).add (hTs ω hω))
  have hlim : ∀ ω, ∃ g : ℝ → ℝ, TendstoUniformly (fun n t => p n t ω) g atTop := by
    intro ω
    by_cases h : ω ∈ G
    · have hc : ∀ t, ∃ l, Tendsto (fun n => p n t ω) atTop (𝓝 l) := fun t =>
        cauchySeq_tendsto_of_complete
          (cauchySeq_of_dist_le_of_summable _ (fun n => hstep n t ω h) (hsum ω h))
      choose g hg using hc
      refine ⟨g, Metric.tendstoUniformly_iff.2 fun ε hε => ?_⟩
      have ht := tendsto_sum_nat_add fun n => q (n + 1) + T (n + 1) ω
      filter_upwards [(tendsto_order.1 ht).2 ε hε] with n hn t
      rw [dist_comm]
      refine (dist_le_tsum_of_dist_le_of_tendsto _ (fun n => hstep n t ω h) (hsum ω h) (hg t)
        n).trans_lt ?_
      simpa [add_comm] using hn
    · refine ⟨fun _ => 0, ?_⟩
      simp only [p, Set.indicator_of_notMem h]
      exact tendsto_const_nhds.tendstoUniformly_const
  choose g hg using hlim
  refine ⟨fun t ω => g ω t, fun t => ?_, fun ω => ?_, fun t ht0 ht1 => ?_⟩
  · exact measurable_of_tendsto_metrizable (fun n => hpm n t)
      (tendsto_pi_nhds.2 fun ω => (hg ω).tendsto_at t)
  · exact (hg ω).continuous (Frequently.of_forall fun n => hpc n ω)
  · -- agreement at a fixed time
    let j : ℕ → ℕ := fun n => min ⌊(2 : ℝ) ^ n * t⌋₊ (2 ^ n - 1)
    have hp : ∀ n, (0 : ℝ) < 2 ^ n := fun n => by positivity
    have hj : ∀ n, j n < 2 ^ n := fun n =>
      (min_le_right _ _).trans_lt (Nat.sub_lt (by positivity) one_pos)
    have hj1 : ∀ n, (j n : ℝ) ≤ 2 ^ n * t := fun n =>
      (Nat.cast_le.2 (min_le_left _ _)).trans (Nat.floor_le (by positivity))
    have hj2 : ∀ n, 2 ^ n * t ≤ j n + 1 := by
      intro n
      rcases le_total ⌊(2 : ℝ) ^ n * t⌋₊ (2 ^ n - 1) with h | h
      · simp only [j, min_eq_left h]; exact (Nat.lt_floor_add_one _).le
      · simp only [j, min_eq_right h]
        rw [Nat.cast_sub Nat.one_le_two_pow]
        push_cast
        have := mul_le_mul_of_nonneg_left ht1 (hp n).le
        linarith
    have hfour : ∀ z : ℕ → Ω → ℝ, (∀ n, ∫⁻ ω, ENNReal.ofReal (z n ω ^ 4) ∂P ≤
        ENNReal.ofReal (C * (1 / 4) ^ n)) → ∑' n, ∫⁻ ω, ENNReal.ofReal (z n ω ^ 4) ∂P ≠ ∞ := by
      intro z hz
      refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hz)
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity)
        ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left C)]
      exact ENNReal.ofReal_ne_top
    have h1 := ae_tendsto_zero_of_fourth (P := P)
      (z := fun n ω => dyInc (fun t => x t ω) n (j n)) (fun n => hDm n _)
      (hfour _ fun n => hDmom n _ (hj n))
    have h2 := ae_tendsto_zero_of_fourth (P := P)
      (z := fun n ω => x t ω - x (j n / 2 ^ n) ω) (fun n => (hx _).sub (hx _))
      (hfour _ fun n => by
        have hle : (j n : ℝ) / 2 ^ n ≤ t := by
          rw [div_le_iff₀ (hp n)]; linarith [hj1 n]
        refine (hmom _ _ (by positivity) hle ht1).trans (ENNReal.ofReal_le_ofReal ?_)
        have h3 : t - j n / 2 ^ n ≤ (1 / 2) ^ n := by
          rw [one_div_pow, sub_le_iff_le_add, ← add_div, le_div_iff₀ (hp n)]
          linarith [hj2 n]
        have h4 : ((1 / 2 : ℝ) ^ n) ^ 2 = (1 / 4) ^ n := by
          rw [← pow_mul, mul_comm n 2, pow_mul]; norm_num
        rw [← h4]
        have : 0 ≤ t - j n / 2 ^ n := sub_nonneg.2 hle
        gcongr)
    filter_upwards [hG, h1, h2] with ω hω h1 h2
    refine tendsto_nhds_unique ((hg ω).tendsto_at t) ?_
    have e : ∀ n, p n t ω = x t ω - x 0 ω - (x t ω - x (j n / 2 ^ n) ω) +
        dyInc (fun t => x t ω) n (j n) * (2 ^ n * t - j n) := by
      intro n
      simp only [p, Set.indicator_of_mem hω]
      rw [dyInterp_eq _ n (j n) t (hj n) (hj1 n) (hj2 n)]
      ring
    simp_rw [e]
    have h3 : Tendsto (fun n => dyInc (fun t => x t ω) n (j n) * (2 ^ n * t - j n)) atTop
        (𝓝 0) := by
      refine squeeze_zero_norm (fun n => ?_) (tendsto_zero_iff_abs_tendsto_zero _ |>.1 h1)
      rw [Real.norm_eq_abs, abs_mul]
      refine mul_le_of_le_one_right (abs_nonneg _) ?_
      rw [abs_of_nonneg (by linarith [hj1 n])]
      linarith [hj2 n]
    have h4 := ((tendsto_const_nhds (x := x t ω - x 0 ω)).sub h2).add h3
    rwa [sub_zero, add_zero] at h4

end Probability

end MartingalePowerUnknownTickSizesSynthesis
