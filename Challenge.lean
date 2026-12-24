/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Topology.UniformSpace.UniformConvergence

/-!
# A memory threshold for adapting to unknown signal strength

Prices move by `X_t = R_t S_t`, with a sign `S_t` and a magnitude `R_t` from a known finite set.
Under the alternative the `m` initial signs and one hidden sign for each word of `m` signs are
independent and fair, and each `S_t` is the hidden sign of the word before it times a fresh
independent sign of mean `θ`. Take a compact set of at least two positive strengths `u = θ² √h`,
with `h = n (n - 1) / (2 · 2 ^ m)`, and let `n` and `h` tend to infinity with `m ≥ 1`. Then one
trading rule, started from capital `α` with `0 < α < 1` and never in debt, can match the best
randomized decision at every strength in the set, with vanishing worst loss, exactly when `m` tends
to infinity. At each fixed `m ≥ 1` the smallest worst loss converges to the strictly positive value
of a Brownian optimization.

This file imports only Mathlib. Its proofs are placeholders. The definitions are the same as in
`MartingalePowerUnknownTickSizesSynthesis/Defs.lean`.
-/

@[expose] public section

noncomputable section

namespace MartingalePowerUnknownTickSizesSynthesis

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators Classical NNReal

/-! ## 1. The finite experiment -/

/-- A record: `m` initial signs, then `n` pairs (magnitude in `R`, sign). A sign is stored as a
`Bool`, `true` for `+1` and `false` for `-1`. -/
abbrev Rec (R : Finset ℝ) (m n : ℕ) : Type :=
  (Fin m → Bool) × (Fin n → {r // r ∈ R} × Bool)

/-- The real sign `±1` of a stored sign. -/
def sgn (b : Bool) : ℝ := if b then 1 else -1

variable {R : Finset ℝ} {m n : ℕ}

/-- The whole sign sequence of a record. Positions `0, …, m - 1` hold the initial signs and
position `m + t` holds the sign of tick `t`, with ticks numbered from `0`. Positions beyond the
record are never used and return `true`. -/
def sig (ω : Rec R m n) (k : ℕ) : Bool :=
  if h : k < m then ω.1 ⟨k, h⟩
  else if h' : k - m < n then (ω.2 ⟨k - m, h'⟩).2 else true

/-- The word before tick `t`: the last `m` signs, in order of time. -/
def word (ω : Rec R m n) (t : Fin n) : Fin m → Bool := fun j => sig ω (t.val + j.val)

/-- The price increment of tick `t`: its magnitude times its sign. -/
def tick (ω : Rec R m n) (t : Fin n) : ℝ := ((ω.2 t).1 : ℝ) * sgn (ω.2 t).2

/-- Two records agree on the initial signs and on every tick numbered below `t`. This is the
information available before tick `t`. -/
def SamePast (t : ℕ) (ω ω' : Rec R m n) : Prop :=
  ω.1 = ω'.1 ∧ ∀ s : Fin n, s.val < t → ω.2 s = ω'.2 s

/-- A null law: a probability law on records, with any initial law, under which every price
increment has conditional mean zero given the information before it. The last clause says that the
increment has total mass zero on each atom of the past. -/
def IsNull (Q : Rec R m n → ℝ) : Prop :=
  (∀ ω, 0 ≤ Q ω) ∧ ∑ ω, Q ω = 1 ∧
  ∀ (t : Fin n) (ω : Rec R m n), ∑ ω', (if SamePast t.val ω ω' then Q ω' * tick ω' t else 0) = 0

/-- The alternative with noise mean `θ` and magnitude law `ν`. The `m` initial signs and the hidden
table `H`, one sign for each word, are independent and fair. The sign of tick `t` is `H` at the word
before `t` times an independent noise sign of mean `θ`, and the magnitudes are independent draws
from `ν`. The table is averaged out. -/
def alt (θ : ℝ) (ν : {r // r ∈ R} → ℝ) (ω : Rec R m n) : ℝ :=
  ∑ H : (Fin m → Bool) → Bool, (1 / 2 : ℝ) ^ m * (1 / 2 : ℝ) ^ (2 ^ m) *
    ∏ t : Fin n, ν (ω.2 t).1 * ((1 + θ * sgn (H (word ω t)) * sgn (ω.2 t).2) / 2)

/-- Trading capital after the first `k` ticks, started at `α`, with stake `y t` on tick `t`. -/
def capital (α : ℝ) (y : Fin n → Rec R m n → ℝ) (k : ℕ) (ω : Rec R m n) : ℝ :=
  α + ∑ t : Fin n, if t.val < k then y t ω * tick ω t else 0

/-- Admissible stakes: each stake is real and depends only on the information before its tick, and
the capital is nonnegative at every time on every record. -/
def Adm (α : ℝ) (y : Fin n → Rec R m n → ℝ) : Prop :=
  (∀ t ω ω', SamePast t.val ω ω' → y t ω = y t ω') ∧ ∀ k ≤ n, ∀ ω, 0 ≤ capital α y k ω

/-- The payoff of a trading decision: `1` if the final capital is at least `1`, and `0` if not. -/
def tradePayoff (α : ℝ) (y : Fin n → Rec R m n → ℝ) (ω : Rec R m n) : ℝ :=
  if 1 ≤ capital α y n ω then 1 else 0

/-- The class of all trading payoffs with starting capital `α`. -/
def tradePayoffs (R : Finset ℝ) (m n : ℕ) (α : ℝ) : Set (Rec R m n → ℝ) :=
  {f | ∃ y : Fin n → Rec R m n → ℝ, Adm α y ∧ f = tradePayoff α y}

/-- The class of all randomized decisions of level `α`: payoffs in `[0, 1]` whose mean is at most
`α` under every null law. -/
def randPayoffs (R : Finset ℝ) (m n : ℕ) (α : ℝ) : Set (Rec R m n → ℝ) :=
  {f | (∀ ω, 0 ≤ f ω ∧ f ω ≤ 1) ∧ ∀ Q, IsNull Q → ∑ ω, Q ω * f ω ≤ α}

/-- The number `h = n (n - 1) / (2 · 2 ^ m)`, the mean number of matching pairs of words under fair
signs. -/
def pairs (m n : ℕ) : ℝ := (n : ℝ) * ((n : ℝ) - 1) / (2 * 2 ^ m)

/-- The noise mean `θ` at strength `u = θ ^ 2 * √h`. It lies in `(0, 1)` when `0 < u < √h`. For a
compact set of strengths and `h → ∞`, this holds for all late horizons. -/
def signal (m n : ℕ) (u : ℝ) : ℝ := √(u / √(pairs m n))

/-- The power of a payoff: its mean under the alternative with noise mean `θ`. -/
def power (θ : ℝ) (ν : {r // r ∈ R} → ℝ) (f : Rec R m n → ℝ) : ℝ := ∑ ω, alt θ ν ω * f ω

/-- The best power at noise mean `θ` over a class of payoffs. -/
def optPower (𝒜 : Set (Rec R m n → ℝ)) (θ : ℝ) (ν : {r // r ∈ R} → ℝ) : ℝ :=
  sSup (power θ ν '' 𝒜)

/-- The worst power loss of one payoff over the strengths in `K`. The benchmark at each strength is
the best randomized decision for that strength. -/
def worstLoss (α : ℝ) (ν : {r // r ∈ R} → ℝ) (K : Set ℝ) (f : Rec R m n → ℝ) : ℝ :=
  ⨆ u : K, (optPower (randPayoffs R m n α) (signal m n u) ν - power (signal m n u) ν f)

/-- The smallest worst power loss `d_j(K)` over a class of payoffs. -/
def minLoss (𝒜 : Set (Rec R m n → ℝ)) (α : ℝ) (ν : {r // r ∈ R} → ℝ) (K : Set ℝ) : ℝ :=
  sInf (worstLoss α ν K '' 𝒜)

/-- The power of a payoff averaged over strengths drawn from `π`. -/
def avgPower (ν : {r // r ∈ R} → ℝ) (π : Measure ℝ) (f : Rec R m n → ℝ) : ℝ :=
  ∫ u, power (signal m n u) ν f ∂π

/-- The best average power over a class of payoffs. -/
def optAvgPower (𝒜 : Set (Rec R m n → ℝ)) (ν : {r // r ∈ R} → ℝ) (π : Measure ℝ) : ℝ :=
  sSup (avgPower ν π '' 𝒜)

/-- A full-support probability law on the magnitudes. -/
def FullLaw (ν : {r // r ∈ R} → ℝ) : Prop := (∀ r, 0 < ν r) ∧ ∑ r, ν r = 1

/-- The number `ρ = μ / √v`, with `μ` the mean and `v` the second moment of the magnitude. -/
def ratio (ν : {r // r ∈ R} → ℝ) : ℝ :=
  (∑ r, ν r * (r : ℝ)) / √(∑ r, ν r * (r : ℝ) ^ 2)

/-- The standard normal distribution function `Φ`. -/
def Phi (x : ℝ) : ℝ := cdf (gaussianReal 0 1) x

/-- The standard normal quantile `Φ⁻¹(p)`, for `0 < p < 1`. -/
def PhiInv (p : ℝ) : ℝ := sInf {x | p ≤ Phi x}

/-- `π` is a Borel probability measure carried by `K`. -/
def IsStrengthLaw (K : Set ℝ) (π : Measure ℝ) : Prop := IsProbabilityMeasure π ∧ π Kᶜ = 0

/-! ## 2. The Brownian optimization

Below, `B` and `A` are the two `D`-dimensional motions, and `Sum.elim B A` is the family of all
`2 D` coordinates. -/

section Brownian

universe u v

variable {Ω : Type u} [MeasurableSpace Ω] {ι : Type v} {D : ℕ}

/-- Independent standard Brownian motions on the time axis `[0, ∞)`: every coordinate is
measurable, is a real Brownian motion in Mathlib's sense (Gaussian finite-dimensional laws with
covariance `min s t`, and almost surely continuous paths), and the coordinate processes are jointly
independent. Only times in `[0, 1]` are used below. -/
structure IsBrownianFamily (W : ι → ℝ≥0 → Ω → ℝ) (P : Measure Ω) : Prop where
  measurable : ∀ i t, Measurable (W i t)
  brownian : ∀ i, IsBrownianReal (W i) P
  independent : iIndepFun (fun i ω t => W i t ω) P

/-- `G` is determined by the paths of all coordinates of `W` up to time `s`: it is measurable for
the σ-algebra generated by `W i r` with `r ≤ s`. -/
def IsPastMeasurable (W : ι → ℝ≥0 → Ω → ℝ) (s : ℝ≥0) (G : Ω → ℝ) : Prop :=
  Measurable[⨆ i, ⨆ r : Set.Iic s, MeasurableSpace.comap (W i r) inferInstance] G

/-- Elementary stochastic integrals over `[0, 1]` against the coordinates of `M`: finite linear
combinations of `G * (M i t - M i s)` with `s ≤ t ≤ 1` and `G` bounded and determined by the
paths of `W` up to time `s`. -/
def elementaryIntegrals (W : ι → ℝ≥0 → Ω → ℝ) (M : Fin D → ℝ≥0 → Ω → ℝ) :
    Submodule ℝ (Ω → ℝ) :=
  Submodule.span ℝ {I | ∃ (i : Fin D) (s t : ℝ≥0) (G : Ω → ℝ), s ≤ t ∧ t ≤ 1 ∧
    IsPastMeasurable W s G ∧ (∃ C, ∀ ω, |G ω| ≤ C) ∧ I = fun ω => G ω * (M i t ω - M i s ω)}

/-- `F` is a stochastic integral `∫₀¹ b_t · dM_t` with `b` square-integrable and predictable for the
filtration of `W`: it is a square-integrable limit in `L²(P)` of elementary integrals. For
coordinates `M` of a Brownian family `W`, this is Itô's definition of the integral. By the Itô
isometry the limits are exactly the integrals of such `b`. -/
def IsItoIntegral (P : Measure Ω) (W : ι → ℝ≥0 → Ω → ℝ) (M : Fin D → ℝ≥0 → Ω → ℝ)
    (F : Ω → ℝ) : Prop :=
  MemLp F 2 P ∧ ∀ ε > 0, ∃ I ∈ elementaryIntegrals W M, ∫ ω, (F ω - I ω) ^ 2 ∂P < ε

/-- The feasible set `𝒞_c`: random variables `F = c + ∫₀¹ b_t · dB_t` with `0 ≤ F ≤ 1` almost
surely, where `b` is predictable for the joint filtration of `B` and `A`. The gains use `B` only. -/
def IsBrownianPayoff (P : Measure Ω) (B A : Fin D → ℝ≥0 → Ω → ℝ) (c : ℝ) (F : Ω → ℝ) : Prop :=
  (∀ᵐ ω ∂P, 0 ≤ F ω ∧ F ω ≤ 1) ∧ IsItoIntegral P (Sum.elim B A) B (fun ω => F ω - c)

/-- The weight `L_u(z) = exp(-D a² / 2) ∏ᵢ cosh(a zᵢ)` with `a = √(u √(2 / D))`. -/
def lik (u : ℝ) (z : Fin D → ℝ) : ℝ :=
  Real.exp (-(D : ℝ) * √(u * √(2 / D)) ^ 2 / 2) * ∏ i, Real.cosh (√(u * √(2 / D)) * z i)

/-- The averaged weight `L_π(z) = ∫ L_u(z) dπ(u)`. -/
def likMix (π : Measure ℝ) (z : Fin D → ℝ) : ℝ := ∫ u, lik u z ∂π

/-- The evidence at time one, `Z₁ = ρ B₁ + √(1 - ρ²) A₁`. -/
def evidence (B A : Fin D → ℝ≥0 → Ω → ℝ) (ρ : ℝ) (ω : Ω) : Fin D → ℝ :=
  fun i => ρ * B i 1 ω + √(1 - ρ ^ 2) * A i 1 ω

/-- The mean `E[F L_π(Z₁)]` of a payoff `F` against the averaged weight. -/
def weightedMean (P : Measure Ω) (B A : Fin D → ℝ≥0 → Ω → ℝ) (ρ : ℝ) (π : Measure ℝ)
    (F : Ω → ℝ) : ℝ := ∫ ω, F ω * likMix π (evidence B A ρ ω) ∂P

/-- The Brownian value `V(π)`: the largest `E[F L_π(Z₁)]` over `F ∈ 𝒞_α`. At a point mass
`Measure.dirac u` it is `V(u)`. -/
def brownianValue (P : Measure Ω) (B A : Fin D → ℝ≥0 → Ω → ℝ) (ρ α : ℝ) (π : Measure ℝ) : ℝ :=
  sSup (weightedMean P B A ρ π '' {F | IsBrownianPayoff P B A α F})

/-- The adaptation gap of a strength law `π`: the average over `u ∼ π` of `V(u)`, minus `V(π)`. -/
def adaptationGap (P : Measure Ω) (B A : Fin D → ℝ≥0 → Ω → ℝ) (ρ α : ℝ) (π : Measure ℝ) : ℝ :=
  (∫ u, brownianValue P B A ρ α (Measure.dirac u) ∂π) - brownianValue P B A ρ α π

/-- The limiting loss `Δ(K)`: the largest adaptation gap over all Borel probabilities on `K`. -/
def brownianLoss (P : Measure Ω) (B A : Fin D → ℝ≥0 → Ω → ℝ) (ρ α : ℝ) (K : Set ℝ) : ℝ :=
  sSup (adaptationGap P B A ρ α '' {π | IsStrengthLaw K π})

end Brownian

/-! ## 3. The results

Throughout, `R` is a finite set of at least two positive magnitudes, `0 < α < 1`, and `ν` is a
full-support law on `R`. In the statements about a fixed memory `m ≥ 1`, the number of words is
`D = 2 ^ m`, and `B`, `A` are any independent standard `D`-dimensional Brownian motions. -/

/-- The normalized mean `ρ = μ / √v` lies strictly between `0` and `1`. -/
theorem ratio_mem_Ioo (R : Finset ℝ) (hR : ∀ r ∈ R, 0 < r) (hcard : 2 ≤ R.card)
    (ν : {r // r ∈ R} → ℝ) (hν : FullLaw ν) :
    0 < ratio ν ∧ ratio ν < 1 := by
  sorry

/-- **The memory threshold.** Let `K` be a compact set of strengths `u = θ² √h > 0` with at least
two points.

First part. Let the horizon `n` and `h = n (n - 1) / (2 · 2 ^ m)` tend to infinity along any
sequence with memories `m ≥ 1`, otherwise unrestricted. Then one trading rule can match the best
randomized decision at every strength in `K` with vanishing loss if and only if `m → ∞`. The same
holds with one randomized decision in place of one trading rule.

Second part. At each fixed memory `m ≥ 1`, as `n → ∞`, the smallest worst-case loss converges for
both classes to the Brownian quantity `brownianLoss`, and this limit is strictly positive. -/
theorem memory_threshold.{u} (R : Finset ℝ) (hR : ∀ r ∈ R, 0 < r) (hcard : 2 ≤ R.card)
    (α : ℝ) (hα : 0 < α ∧ α < 1) (ν : {r // r ∈ R} → ℝ) (hν : FullLaw ν)
    (K : Set ℝ) (hK : IsCompact K) (hpos : ∀ u ∈ K, 0 < u) (htwo : K.Nontrivial) :
    (∀ m n : ℕ → ℕ, (∀ i, 1 ≤ m i) → Tendsto n atTop atTop →
      Tendsto (fun i => pairs (m i) (n i)) atTop atTop →
      (Tendsto (fun i => minLoss (tradePayoffs R (m i) (n i) α) α ν K) atTop (𝓝 0) ↔
        Tendsto m atTop atTop) ∧
      (Tendsto (fun i => minLoss (randPayoffs R (m i) (n i) α) α ν K) atTop (𝓝 0) ↔
        Tendsto m atTop atTop)) ∧
    (∀ m : ℕ, 1 ≤ m → ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (B A : Fin (2 ^ m) → ℝ≥0 → Ω → ℝ), IsBrownianFamily (Sum.elim B A) P →
      0 < brownianLoss P B A (ratio ν) α K ∧
      Tendsto (fun n => minLoss (tradePayoffs R m n α) α ν K) atTop
        (𝓝 (brownianLoss P B A (ratio ν) α K)) ∧
      Tendsto (fun n => minLoss (randPayoffs R m n α) α ν K) atTop
        (𝓝 (brownianLoss P B A (ratio ν) α K))) := by
  sorry

/-- **Growing memory.** There is one family of admissible stakes, chosen from `R`, `α`, `m`, `n`
alone, that works for every full-support law `ν`, every strength and every sequence with
`m, n, h → ∞`. Its power, the best trading power and the best randomized power all converge to
`Φ(Φ⁻¹(α) + ρ u)`, uniformly over `u` in each compact set of positive strengths. They also converge
to `Φ(Φ⁻¹(α) + ρ τ)` along any noise means `θ ∈ (0, 1)` with `θ² √h → τ ∈ (0, ∞)`. No condition is
placed on the number of visits to a word. -/
theorem growing_memory_power (R : Finset ℝ) (hR : ∀ r ∈ R, 0 < r) (hcard : 2 ≤ R.card)
    (α : ℝ) (hα : 0 < α ∧ α < 1) :
    ∃ y : (m n : ℕ) → Fin n → Rec R m n → ℝ, (∀ m n, Adm α (y m n)) ∧
      ∀ ν : {r // r ∈ R} → ℝ, FullLaw ν → ∀ m n : ℕ → ℕ,
        Tendsto m atTop atTop → Tendsto n atTop atTop →
        Tendsto (fun i => pairs (m i) (n i)) atTop atTop →
        (∀ K : Set ℝ, IsCompact K → (∀ u ∈ K, 0 < u) →
          TendstoUniformlyOn (fun i u => power (signal (m i) (n i) u) ν
              (tradePayoff α (y (m i) (n i))))
            (fun u => Phi (PhiInv α + ratio ν * u)) atTop K ∧
          TendstoUniformlyOn (fun i u => optPower (tradePayoffs R (m i) (n i) α)
              (signal (m i) (n i) u) ν)
            (fun u => Phi (PhiInv α + ratio ν * u)) atTop K ∧
          TendstoUniformlyOn (fun i u => optPower (randPayoffs R (m i) (n i) α)
              (signal (m i) (n i) u) ν)
            (fun u => Phi (PhiInv α + ratio ν * u)) atTop K) ∧
        (∀ (θ : ℕ → ℝ) (τ : ℝ), (∀ i, 0 < θ i ∧ θ i < 1) → 0 < τ →
          Tendsto (fun i => θ i ^ 2 * √(pairs (m i) (n i))) atTop (𝓝 τ) →
          Tendsto (fun i => power (θ i) ν (tradePayoff α (y (m i) (n i)))) atTop
            (𝓝 (Phi (PhiInv α + ratio ν * τ))) ∧
          Tendsto (fun i => optPower (tradePayoffs R (m i) (n i) α) (θ i) ν) atTop
            (𝓝 (Phi (PhiInv α + ratio ν * τ))) ∧
          Tendsto (fun i => optPower (randPayoffs R (m i) (n i) α) (θ i) ν) atTop
            (𝓝 (Phi (PhiInv α + ratio ν * τ)))) := by
  sorry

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
  sorry

/-- **Best average power at fixed memory.** Fix `m ≥ 1` and a compact set `K` of positive strengths.
Let `s n` be Borel strength maps converging to the identity uniformly on `K`. The choice `s n = id`
gives the unperturbed statement. As `n → ∞`, the best power averaged over the strengths `s n u`,
`u ∼ π`, converges to `V(π)` for both classes, uniformly over all Borel probabilities `π` on `K`. -/
theorem fixed_memory_average_power.{u} (R : Finset ℝ) (hR : ∀ r ∈ R, 0 < r) (hcard : 2 ≤ R.card)
    (α : ℝ) (hα : 0 < α ∧ α < 1) (ν : {r // r ∈ R} → ℝ) (hν : FullLaw ν)
    (K : Set ℝ) (hK : IsCompact K) (hpos : ∀ u ∈ K, 0 < u) (m : ℕ) (hm : 1 ≤ m)
    (s : ℕ → ℝ → ℝ) (hs : ∀ n, Measurable (s n)) (hsK : TendstoUniformlyOn s id atTop K)
    (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (B A : Fin (2 ^ m) → ℝ≥0 → Ω → ℝ) (hW : IsBrownianFamily (Sum.elim B A) P) :
    ∀ ε > 0, ∀ᶠ n in atTop, ∀ π : Measure ℝ, IsStrengthLaw K π →
      |optAvgPower (tradePayoffs R m n α) ν (π.map (s n)) -
        brownianValue P B A (ratio ν) α π| < ε ∧
      |optAvgPower (randPayoffs R m n α) ν (π.map (s n)) -
        brownianValue P B A (ratio ν) α π| < ε := by
  sorry

/-- **Exact loss at fixed memory.** Fix `m ≥ 1` and a nonempty compact set `K` of positive
strengths. The largest adaptation gap `Δ(K)` is attained by some Borel probability on `K`. It is
zero if `K` is a single point and strictly positive if `K` has two points. As `n → ∞`, the smallest
worst-case loss converges to `Δ(K)` for both classes. The limits also hold when each strength `u ∈
K` is replaced by `s n u`, for Borel maps `s n` converging to the identity uniformly on `K`. The
choice `s n = id` gives the unperturbed statement. -/
theorem fixed_memory_loss.{u} (R : Finset ℝ) (hR : ∀ r ∈ R, 0 < r) (hcard : 2 ≤ R.card)
    (α : ℝ) (hα : 0 < α ∧ α < 1) (ν : {r // r ∈ R} → ℝ) (hν : FullLaw ν)
    (K : Set ℝ) (hK : IsCompact K) (hpos : ∀ u ∈ K, 0 < u) (hne : K.Nonempty)
    (m : ℕ) (hm : 1 ≤ m)
    (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (B A : Fin (2 ^ m) → ℝ≥0 → Ω → ℝ) (hW : IsBrownianFamily (Sum.elim B A) P) :
    (∃ π, IsStrengthLaw K π ∧
      adaptationGap P B A (ratio ν) α π = brownianLoss P B A (ratio ν) α K) ∧
    (K.Subsingleton → brownianLoss P B A (ratio ν) α K = 0) ∧
    (K.Nontrivial → 0 < brownianLoss P B A (ratio ν) α K) ∧
    ∀ s : ℕ → ℝ → ℝ, (∀ n, Measurable (s n)) → TendstoUniformlyOn s id atTop K →
      Tendsto (fun n => minLoss (tradePayoffs R m n α) α ν (s n '' K)) atTop
        (𝓝 (brownianLoss P B A (ratio ν) α K)) ∧
      Tendsto (fun n => minLoss (randPayoffs R m n α) α ν (s n '' K)) atTop
        (𝓝 (brownianLoss P B A (ratio ν) α K)) := by
  sorry

/-- **Every genuine mixture of strengths has a strict gap.** For `0 < ρ < 1`, `m ≥ 1` and any Borel
probability `π` on a compact set of positive strengths that is not a point mass, the adaptation gap
of `π` is strictly positive. -/
theorem mixture_gap_pos.{u} (ρ : ℝ) (hρ : 0 < ρ ∧ ρ < 1)
    (α : ℝ) (hα : 0 < α ∧ α < 1) (m : ℕ) (hm : 1 ≤ m)
    (K : Set ℝ) (hK : IsCompact K) (hpos : ∀ u ∈ K, 0 < u)
    (π : Measure ℝ) (hπ : IsStrengthLaw K π) (hmix : ∀ u, π ≠ Measure.dirac u)
    (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (B A : Fin (2 ^ m) → ℝ≥0 → Ω → ℝ) (hW : IsBrownianFamily (Sum.elim B A) P) :
    0 < adaptationGap P B A ρ α π := by
  sorry

/-- **Attainment at fixed memory without knowing the magnitude law.** Fix `m ≥ 1` and a nonempty
compact set `K` of positive strengths.

First part. There is one family of admissible stakes, chosen from `R`, `α`, `m`, `n`, `K` alone,
whose worst loss over `K` converges to the optimal limit `Δ(K)` for every full-support law `ν`.

Second part. For each Borel probability `π` on `K` there is one family of admissible stakes, chosen
from `R`, `α`, `m`, `n`, `π` alone, whose average power converges to the optimal limit `V(π)` for
every full-support law `ν`.

The same families work when each strength `u ∈ K` is replaced by `s n u`, for any Borel maps `s n`
converging to the identity uniformly on `K`. The choice `s n = id` gives the unperturbed statement.
-/
theorem fixed_memory_attainment.{u} (R : Finset ℝ) (hR : ∀ r ∈ R, 0 < r) (hcard : 2 ≤ R.card)
    (α : ℝ) (hα : 0 < α ∧ α < 1) (K : Set ℝ) (hK : IsCompact K) (hpos : ∀ u ∈ K, 0 < u)
    (hne : K.Nonempty) (m : ℕ) (hm : 1 ≤ m) :
    (∃ y : (n : ℕ) → Fin n → Rec R m n → ℝ, (∀ n, Adm α (y n)) ∧
      ∀ ν : {r // r ∈ R} → ℝ, FullLaw ν →
      ∀ s : ℕ → ℝ → ℝ, (∀ n, Measurable (s n)) → TendstoUniformlyOn s id atTop K →
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (B A : Fin (2 ^ m) → ℝ≥0 → Ω → ℝ), IsBrownianFamily (Sum.elim B A) P →
        Tendsto (fun n => worstLoss α ν (s n '' K) (tradePayoff α (y n))) atTop
          (𝓝 (brownianLoss P B A (ratio ν) α K))) ∧
    ∀ π : Measure ℝ, IsStrengthLaw K π →
      ∃ y : (n : ℕ) → Fin n → Rec R m n → ℝ, (∀ n, Adm α (y n)) ∧
        ∀ ν : {r // r ∈ R} → ℝ, FullLaw ν →
        ∀ s : ℕ → ℝ → ℝ, (∀ n, Measurable (s n)) → TendstoUniformlyOn s id atTop K →
        ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
          (B A : Fin (2 ^ m) → ℝ≥0 → Ω → ℝ), IsBrownianFamily (Sum.elim B A) P →
          Tendsto (fun n => avgPower ν (π.map (s n)) (tradePayoff α (y n))) atTop
            (𝓝 (brownianValue P B A (ratio ν) α π)) := by
  sorry

end MartingalePowerUnknownTickSizesSynthesis
