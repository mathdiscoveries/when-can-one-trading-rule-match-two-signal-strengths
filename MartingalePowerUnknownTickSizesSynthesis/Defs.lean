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
# Definitions

The finite trading experiment, its classes of decisions and losses, and the Brownian optimization
that describes the limits at fixed memory. The same definitions appear in `Challenge.lean`.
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

end MartingalePowerUnknownTickSizesSynthesis
