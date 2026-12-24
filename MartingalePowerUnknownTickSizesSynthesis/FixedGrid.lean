/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module


public import MartingalePowerUnknownTickSizesSynthesis.GrowOK

/-!
# The grid for a fixed memory
-/

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace MartingalePowerUnknownTickSizesSynthesis

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators Classical NNReal ENNReal

/-- A numbering of the words. -/
def wen (m : ℕ) : Fin (2 ^ m) ≃ (Fin m → Bool) :=
  (Fintype.equivFinOfCardEq (by simp)).symm

/-- The indicator that the word at `t` is `w`. -/
def wI (m : ℕ) (w : Fin m → Bool) (t : ℕ) (x : ℕ → Bool) : ℝ := if wd m x t = w then 1 else 0

theorem wd_dep {m t : ℕ} {x y : ℕ → Bool} (h : ∀ q < m + t, x q = y q) : wd m x t = wd m y t :=
  funext fun j => h _ (by omega)

theorem wI_dep (m : ℕ) (w : Fin m → Bool) (t : ℕ) : DepBelow (m + t) (wI m w t) := fun x y h => by
  simp only [wI, wd_dep h]

theorem wI_01 (m : ℕ) (w : Fin m → Bool) (t : ℕ) (x : ℕ → Bool) : 0 ≤ wI m w t x ∧ wI m w t x ≤ 1 := by
  unfold wI; split_ifs <;> norm_num

variable {R : Finset ℝ} {m n : ℕ} {ν : {r // r ∈ R} → ℝ}

theorem E0_wI (w : Fin m → Bool) {t : ℕ} (ht : t ≤ n) {F : (ℕ → Bool) → ℝ} (hF : DepBelow t F) :
    E0 ν (fun ω : Rec R m n => F (sig ω) * wI m w t (sig ω)) =
      (1 / 2) ^ m * E0 ν fun ω : Rec R m n => F (sig ω) := by
  have h1 := E0_match (R := R) (ν := ν) (m := m) (n := n) m (p := t) (by omega) (F := F)
    (fun j _ => hF.inv (Nat.le_add_right t j))
    (a := fun j _ => if h : j < m then w ⟨j, h⟩ else true) fun j k _ _ => fun x => rfl
  rw [← h1]
  refine E0_congr fun ω => ?_
  have : (∀ j < m, sig ω (t + j) = if h : j < m then w ⟨j, h⟩ else true) ↔ wd m (sig ω) t = w := by
    rw [funext_iff, Fin.forall_iff]
    refine forall₂_congr fun j hj => ?_
    rw [dite_eq_left hj]; rfl
  simp only [wI, this]

/-- The number of visits to a word concentrates. -/
theorem E0_visits (hν : IsLaw ν) (w : Fin m → Bool) {N : ℕ} (hN : N ≤ n) :
    E0 ν (fun ω : Rec R m n => |∑ t ∈ Finset.range N, (wI m w t (sig ω) - (1 / 2) ^ m)|) ≤
      √(n * (2 * m)) := by
  refine (E0_abs_le_sqrt hν _).trans (Real.sqrt_le_sqrt ?_)
  set d : ℝ := (1 / 2) ^ m with hd
  have hd0 : 0 ≤ d := by positivity
  have hd1 : d ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have m1 : ∀ t ≤ n, E0 ν (fun ω : Rec R m n => wI m w t (sig ω)) = d := fun t ht => by
    have := E0_wI (R := R) (ν := ν) w ht (F := fun _ => 1) fun _ _ _ => rfl
    simp only [one_mul, E0_const hν, mul_one] at this
    exact this
  have far : ∀ t t' : ℕ, t + m ≤ t' → t' ≤ n → E0 ν (fun ω : Rec R m n =>
      (wI m w t (sig ω) - d) * (wI m w t' (sig ω) - d)) = 0 := fun t t' h1 h2 => by
    have e : ∀ x : ℕ → Bool, (wI m w t x - d) * (wI m w t' x - d) =
        (wI m w t x - d) * wI m w t' x - d * (wI m w t x - d) := fun x => by ring
    simp only [e]
    rw [E0_sub, E0_mul_left, E0_wI (F := fun x => wI m w t x - d) w h2 fun x y hxy => by
      have : wI m w t x = wI m w t y := wI_dep m w t x y fun q hq => hxy q (by omega)
      simp only [this]]
    ring
  refine (E0_sum_sq_le N (fun t (ω : Rec R m n) => wI m w t (sig ω) - d)
    (fun t t' => if t < t' + m ∧ t' < t + m then (1 : ℝ) else 0) (2 * m)
    (fun t ht t' ht' => ?_) fun t _ => card_band N t m).trans ?_
  · split_ifs with hc
    · rw [← E0_const (m := m) (n := n) hν 1]
      refine E0_mono hν fun ω => ?_
      have a := wI_01 m w t (sig ω)
      have b := wI_01 m w t' (sig ω)
      have a' : |wI m w t (sig ω) - d| ≤ 1 := by rw [abs_le]; constructor <;> linarith
      have b' : |wI m w t' (sig ω) - d| ≤ 1 := by rw [abs_le]; constructor <;> linarith
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      nlinarith [abs_nonneg (wI m w t (sig ω) - d), abs_nonneg (wI m w t' (sig ω) - d)]
    · rcases le_or_gt (t + m) t' with h1 | h1
      · exact (far t t' h1 (by omega)).le
      · simp only [mul_comm (wI m w t _ - d)]
        exact (far t' t (by omega) (by omega)).le
  · have : (N : ℝ) ≤ n := by exact_mod_cast hN
    gcongr

/-- The size of the fixed-memory weight. -/
def fδ (m n : ℕ) : ℝ := √((2 ^ m : ℕ) / n)

/-- The fixed-memory weight of the word `w`. -/
def fw (m n : ℕ) (w : Fin m → Bool) (t : ℕ) (x : ℕ → Bool) : ℝ :=
  if kk n ≤ t ∧ t < n - kk n ∧ wd m x t = w then fδ m n else 0

theorem fδ_sq (m n : ℕ) : fδ m n ^ 2 = (2 ^ m : ℕ) / n := Real.sq_sqrt (by positivity)

/-- The grid of a fixed memory `m`. The horizon number `i` is `i` ticks. -/
def fG (m : ℕ) : Grid (2 ^ m) where
  m _ := m
  n i := i
  k₀ i := kk i
  k₁ i := kk i
  c i j t := fw m i (wen m j) t
  τ i s := ⌊(s : ℝ) * i⌋₊
  δ i := fδ m i
  C := (2 ^ m : ℕ)

theorem inv_sqrt_lim : Tendsto (fun n : ℕ => 1 / √(n : ℝ)) atTop (𝓝 0) := by
  simp only [one_div]
  exact tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)

theorem fw_sum (m n N : ℕ) (hN : N ≤ n) (w : Fin m → Bool) (x : ℕ → Bool) :
    |∑ t ∈ Finset.range N, fw m n w t x * fw m n w t x -
      (2 ^ m : ℕ) / n * ∑ t ∈ Finset.range N, wI m w t x| ≤ (2 ^ m : ℕ) * (2 * (kk n / n)) := by
  set a : ℝ := (2 ^ m : ℕ) / n with ha
  have ha0 : 0 ≤ a := by positivity
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have h1 : ∀ t ∈ Finset.range N, |fw m n w t x * fw m n w t x - a * wI m w t x| ≤
      a * ((if t < kk n then 1 else 0) + if n - kk n ≤ t then 1 else 0) := fun t _ => by
    have p0 := fδ_sq m n
    rw [sq, ← ha] at p0
    unfold fw wI
    by_cases h1 : t < kk n
    · have h1' : ¬(kk n ≤ t ∧ t < n - kk n ∧ wd m x t = w) := by omega
      rw [ite_eq_right h1', ite_eq_left h1]
      split_ifs <;> simp [abs_of_nonneg ha0] <;> linarith
    by_cases h2 : n - kk n ≤ t
    · have h2' : ¬(kk n ≤ t ∧ t < n - kk n ∧ wd m x t = w) := by omega
      rw [ite_eq_right h2', ite_eq_right h1, ite_eq_left h2]
      split_ifs <;> simp [abs_of_nonneg ha0] <;> linarith
    rw [ite_eq_right h1, ite_eq_right h2]
    by_cases h3 : wd m x t = w
    · rw [ite_eq_left ⟨not_lt.1 h1, not_le.1 h2, h3⟩, ite_eq_left h3, p0]; simp
    · have : ¬(kk n ≤ t ∧ t < n - kk n ∧ wd m x t = w) := fun h => h3 h.2.2
      rw [ite_eq_right this, ite_eq_right h3]; simp
  refine (Finset.sum_le_sum h1).trans ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_boole, Finset.sum_boole]
  have hk := kk_two n
  have c1 : ((Finset.range N).filter (fun t => t < kk n)).card ≤ kk n := by
    refine (Finset.card_le_card (t := Finset.range (kk n)) fun t ht => ?_).trans (by simp)
    simp only [Finset.mem_filter, Finset.mem_range] at ht ⊢; omega
  have c2 : ((Finset.range N).filter (fun t => n - kk n ≤ t)).card ≤ kk n := by
    refine (Finset.card_le_card (t := Finset.Ico (n - kk n) n) fun t ht => ?_).trans ?_
    · simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico] at ht ⊢; omega
    · rw [Nat.card_Ico]; omega
  have c1' : (((Finset.range N).filter (fun t => t < kk n)).card : ℝ) ≤ kk n := by exact_mod_cast c1
  have c2' : (((Finset.range N).filter (fun t => n - kk n ≤ t)).card : ℝ) ≤ kk n := by
    exact_mod_cast c2
  calc _ ≤ a * (kk n + kk n) := by gcongr
    _ = _ := by rw [ha]; ring

/-- The fixed-memory grid is a grid. -/
theorem fG_ok (m : ℕ) (R : Finset ℝ) : (fG m).OK R where
  dep i j t x y h := by
    change fw m i _ t x = fw m i _ t y
    have hw : wd m x t = wd m y t := wd_dep h
    simp only [fw, hw]
  early i j t x ht := ite_eq_right fun hk => absurd hk.1 (not_le.2 ht)
  late i j t x ht := ite_eq_right fun hk => absurd hk.2.1 (not_lt.2 ht)
  bound i j t x := by
    change |fw m i _ t x| ≤ fδ m i
    have : 0 ≤ fδ m i := Real.sqrt_nonneg _
    unfold fw; split_ifs
    · rw [abs_of_nonneg this]
    · rw [abs_zero]; exact this
  δ0 := by
    have h1 := inv_sqrt_lim.const_mul (√((2 ^ m : ℕ) : ℝ))
    rw [mul_zero] at h1
    refine h1.congr fun n => ?_
    change _ = fδ m n
    rw [fδ, Real.sqrt_div (by positivity)]; ring
  energy i x N := by
    change ∑ t ∈ Finset.range N, ∑ j, fw m i (wen m j) t x ^ 2 ≤ ((2 ^ m : ℕ) : ℝ)
    have h1 : ∀ t, ∑ j, fw m i (wen m j) t x ^ 2 ≤ if t < i then ((2 ^ m : ℕ) : ℝ) / i else 0 :=
      fun t => by
        rw [Equiv.sum_comp (wen m) (fun w => fw m i w t x ^ 2)]
        by_cases ht : kk i ≤ t ∧ t < i - kk i
        · have : ∀ w, fw m i w t x ^ 2 = if wd m x t = w then ((2 ^ m : ℕ) : ℝ) / i else 0 := fun w => by
            unfold fw
            by_cases hw : wd m x t = w
            · rw [ite_eq_left ⟨ht.1, ht.2, hw⟩, ite_eq_left hw, fδ_sq]
            · rw [ite_eq_right fun h => hw h.2.2, ite_eq_right hw]; norm_num
          rw [Finset.sum_congr rfl fun w _ => this w, Finset.sum_ite_eq,
            ite_eq_left (Finset.mem_univ _), ite_eq_left (by omega)]
        · have : ∀ w, fw m i w t x ^ 2 = 0 := fun w => by
            unfold fw
            rw [ite_eq_right fun h => ht ⟨h.1, h.2.1⟩]; norm_num
          rw [Finset.sum_congr rfl fun w _ => this w, Finset.sum_const_zero]
          split_ifs <;> positivity
    refine (Finset.sum_le_sum fun t _ => h1 t).trans ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have c1 : (((Finset.range N).filter (fun t => t < i)).card : ℝ) ≤ i := by
      have : ((Finset.range N).filter (fun t => t < i)).card ≤ i := by
        refine (Finset.card_le_card (t := Finset.range i) fun t ht => ?_).trans (by simp)
        simp only [Finset.mem_filter, Finset.mem_range] at ht ⊢; omega
      exact_mod_cast this
    calc _ ≤ (i : ℝ) * (((2 ^ m : ℕ) : ℝ) / i) := by gcongr
      _ ≤ _ := by
          rcases Nat.eq_zero_or_pos i with rfl | hi
          · simp
          · have : (0 : ℝ) < i := by exact_mod_cast hi
            exact le_of_eq (by field_simp)
  mono i a b hab := by
    have : (a : ℝ) ≤ b := by exact_mod_cast hab
    exact Nat.floor_mono (by gcongr)
  one i := by simp [fG]
  k₁_top := kk_top
  k_le i := kk_two _
  lln νs hν s hs j j' := by
    change Tendsto (fun i => E0 (νs i) fun ω : Rec R m i => |∑ t ∈ Finset.range ⌊(s : ℝ) * i⌋₊,
      fw m i (wen m j) t (sig ω) * fw m i (wen m j') t (sig ω) - if j = j' then (s : ℝ) else 0|)
      atTop (𝓝 0)
    by_cases hj : j = j'
    · subst hj
      simp only [ite_true]
      set w := wen m j
      have l1 : Tendsto (fun i : ℕ => ((2 ^ m : ℕ) : ℝ) * (√(2 * m) * (1 / √(i : ℝ))) +
          |(⌊(s : ℝ) * i⌋₊ : ℝ) / i - s| + ((2 ^ m : ℕ) : ℝ) * (2 * (kk i / i))) atTop (𝓝 0) := by
        have a1 : Tendsto (fun i : ℕ => (⌊(s : ℝ) * i⌋₊ : ℝ) / i) atTop (𝓝 s) :=
          (tendsto_nat_floor_mul_div_atTop s.coe_nonneg).comp tendsto_natCast_atTop_atTop
        have a2 := ((inv_sqrt_lim.const_mul (√(2 * m))).const_mul (((2 ^ m : ℕ) : ℝ))).add
          (a1.sub_const (s : ℝ)).abs
        have a3 := a2.add ((kk_lim.const_mul 2).const_mul (((2 ^ m : ℕ) : ℝ)))
        convert a3 using 2; simp
      refine squeeze_zero' (Eventually.of_forall fun i => E0_nonneg (hν i) fun _ => abs_nonneg _) ?_ l1
      filter_upwards [eventually_ge_atTop 1] with i hi
      have hi0 : (0 : ℝ) < i := by exact_mod_cast hi
      set N := ⌊(s : ℝ) * i⌋₊ with hN
      have hNn : N ≤ i := Nat.floor_le_of_le
        (mul_le_of_le_one_left (Nat.cast_nonneg _) (by exact_mod_cast hs))
      have hD : ((2 ^ m : ℕ) : ℝ) * (1 / 2) ^ m = 1 := by
        push_cast; rw [← mul_pow]; norm_num
      have hpt : ∀ x : ℕ → Bool, |∑ t ∈ Finset.range N, fw m i w t x * fw m i w t x - (s : ℝ)| ≤
          ((2 ^ m : ℕ) : ℝ) / i * |∑ t ∈ Finset.range N, (wI m w t x - (1 / 2) ^ m)| +
            (|(N : ℝ) / i - s| + ((2 ^ m : ℕ) : ℝ) * (2 * (kk i / i))) := fun x => by
        have b1 := fw_sum m i N hNn w x
        have b2 : ((2 ^ m : ℕ) : ℝ) / i * ∑ t ∈ Finset.range N, wI m w t x - N / i =
            ((2 ^ m : ℕ) : ℝ) / i * ∑ t ∈ Finset.range N, (wI m w t x - (1 / 2) ^ m) := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_sub]
          have : ((2 ^ m : ℕ) : ℝ) / i * (N * (1 / 2) ^ m) = N / i := by
            calc _ = (((2 ^ m : ℕ) : ℝ) * (1 / 2) ^ m) * (N / i) := by ring
              _ = _ := by rw [hD, one_mul]
          rw [this]
        have b3 : ((2 ^ m : ℕ) : ℝ) / i * |∑ t ∈ Finset.range N, (wI m w t x - (1 / 2) ^ m)| =
            |((2 ^ m : ℕ) : ℝ) / i * ∑ t ∈ Finset.range N, wI m w t x - N / i| := by
          rw [b2, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((2 ^ m : ℕ) : ℝ) / i)]
        rw [b3]
        have t1 := abs_sub_le (∑ t ∈ Finset.range N, fw m i w t x * fw m i w t x)
          (((2 ^ m : ℕ) : ℝ) / i * ∑ t ∈ Finset.range N, wI m w t x) s
        have t2 := abs_sub_le (((2 ^ m : ℕ) : ℝ) / i * ∑ t ∈ Finset.range N, wI m w t x) (N / i) s
        linarith
      refine (E0_mono (hν i) fun ω => hpt (sig ω)).trans ?_
      rw [E0_add, E0_mul_left, E0_const (hν i)]
      have b4 := E0_visits (R := R) (hν i) w hNn
      have b5 : ((2 ^ m : ℕ) : ℝ) / i * √(i * (2 * m)) =
          ((2 ^ m : ℕ) : ℝ) * (√(2 * m) * (1 / √(i : ℝ))) := by
        rw [Real.sqrt_mul hi0.le]
        have := Real.mul_self_sqrt hi0.le
        have hs0 := (Real.sqrt_pos.2 hi0).ne'
        field_simp
        linear_combination √(2 * (m : ℝ)) * this
      have b6 := mul_le_mul_of_nonneg_left b4 (by positivity : (0 : ℝ) ≤ ((2 ^ m : ℕ) : ℝ) / i)
      rw [b5] at b6
      linarith
    · have : ∀ i (ω : Rec R m i), |∑ t ∈ Finset.range ⌊(s : ℝ) * i⌋₊,
          fw m i (wen m j) t (sig ω) * fw m i (wen m j') t (sig ω) -
            if j = j' then (s : ℝ) else 0| = 0 := fun i ω => by
        rw [ite_eq_right hj, sub_zero, abs_eq_zero]
        refine Finset.sum_eq_zero fun t _ => ?_
        unfold fw
        by_cases h1 : wd m (sig ω) t = wen m j
        · have h2 : ¬(kk i ≤ t ∧ t < i - kk i ∧ wd m (sig ω) t = wen m j') := fun h =>
            hj ((wen m).injective (h1.symm.trans h.2.2))
          rw [ite_eq_right h2, mul_zero]
        · rw [ite_eq_right fun h => h1 h.2.2, zero_mul]
      simp only [this, E0_const (hν _)]
      exact tendsto_const_nhds

end MartingalePowerUnknownTickSizesSynthesis
