# How the Lean proof goes

`proof.md` is the written proof of the finding. The Lean proof has the same overall plan: Brownian motion
describes the limits at fixed memory, a duality formula gives the value, a strict gap at fixed memory gives
the obstruction, and with growing memory the experiment becomes a one-dimensional Gaussian one. It takes
another route at several steps, listed at the end. File names are relative to
`MartingalePowerUnknownTickSizesSynthesis/`.

Throughout, `0 < α < 1`, the finite set `R` has at least two magnitudes, all positive, `ν` is a probability law
on `R` with full support, and `ρ = μ / √v`. At fixed memory `m ≥ 1` the dimension is `D = 2 ^ m`. The reference
law has fair independent signs and independent magnitudes of law `ν`. Its means are finite sums (`Ref.lean`,
`E0`).

## 1. Brownian integrals

Mathlib has no stochastic integral, no martingale representation theorem and no construction of Brownian
motion.

- **Existence** (`Isonormal.lean`, `Chaining.lean`, `BrownianExistence.lean`). An isonormal Gaussian map on
  `L²(ℝ)` gives a process with the covariance `min s t`. Dyadic interpolation gives continuous paths.
- **Totality** (`TrigTotal.lean`, `trig_total`). An integrable function decided by the paths up to time `s` is
  zero if it is orthogonal to `cos(φ + ℓ)` for every phase `φ` and every finite linear combination `ℓ` of path
  values up to time `s`.
- **Representation** (`Rep.lean`, `rep`). A square-integrable function of the paths up to time one is zero if it
  has mean zero and is orthogonal to all elementary integrals whose coefficient is a cosine of path values. The
  proof writes `exp(s_k) cos(φ + Θ_k)` as a telescoping sum over a time grid with `N` steps. Each step is an
  elementary integral plus a remainder. The remainders are pairwise orthogonal and their mean squares add up to at
  most a constant over `N`.
- **Which functions are integrals** (`Ito.lean`, `ItoChar.lean`). A square-integrable function of the paths up to
  time one is an integral against some of the coordinates exactly when it has mean zero and is orthogonal to the
  elementary integrals against the other coordinates. So a payoff of level `c` is a function of the paths with
  values in `[0, 1]` and mean `c` that is orthogonal to the integrals against `A` (`Payoff.lean`, `payoff_iff`).

## 2. Duality and the exact loss as a minimax

- **One separation theorem** (`Separation.lean`, `separation`). It is a Hahn-Banach argument for the sublinear
  function `X ↦ E X₊`. It produces one payoff that meets a whole family of lower bounds, as soon as no finite
  nonnegative combination of the bounds violates the dual inequality (`Payoff.lean`, `exists_payoff`).
- **The dual formula** (`Duality.lean`, `strong_duality`). For one weight the theorem gives an optimal payoff and
  the equality of the value with the infimum of `q α + E (L - q - G)₊` over real `q` and integrals `G` against `A`.
- **The loss** (`Loss.lean`). For the weights `L_u`, `u ∈ K`, it gives a payoff whose shortfall at every strength
  in `K` is at most the largest gap `Δ(K)` (`exists_loss_payoff`). For nonempty compact `K` the largest gap is attained by a
  probability on `K` (`exists_max_gap`), and it is zero if `K` is one point (`loss_subsingleton`).

## 3. The optimizer is binary and unique

Let `F` be an optimal payoff for `L_π`, with `π` carried by a compact set of positive strengths, and let `C_s` be
its conditional mean at time `s`. From a time `s < 1` one may replace `F`, on any event known at time `s`, by the
threshold payoff that starts from `C_s` and trades one coordinate direction (`Splice.lean`, `Threshold.lean`,
`splice_thr`). On the event that `C_s` lies in `[ε, 1 - ε]` and the slope of the weight in that direction is at
least a positive constant, this gains at least a constant times `√(1 - s)` times the probability of the event
(`FirstOrder.lean`, `first_order_gain`). The payoff `F` itself gains at most a constant times
`√(1 - s) (‖F - C_s‖ + √(1 - s))`, in the mean-square norm, because `C_s` is known at time `s`. Fix a coordinate
`i`, a sign `σ` and `δ > 0`. Where `σ Z_s(i) ≥ δ`, the slope in that direction has a positive lower bound. So the
probability that `C_s` lies in `[ε, 1 - ε]` and `σ Z_s(i) ≥ δ` is at most a constant times
`‖F - C_s‖ + √(1 - s)`, which tends to zero as `s → 1` (`Undecided.lean`, `undecided_small`). Hence `F` is `0` or
`1` almost surely (`Binary.lean`, `optimal_binary`). The average of two optimal payoffs is optimal, so it is binary as
well, and the two agree (`optimal_unique`).

## 4. Two strengths never share an optimizer

This is the step where the Lean proof differs most from `proof.md`. Suppose a payoff `F` is optimal for two
amplitudes `0 < a < b`, with `D ≥ 2`. It is binary, and it is zero with positive probability because `α < 1`.

1. **Not too small** (`GapLow.lean`, `low_rare`). For an optimal payoff, the conditional mean at time `s` is below
   `exp(-Λ / (1 - s))` only on a rare event, among the paths whose evidence is bounded. Otherwise moving a little
   capital there would pay.
2. **Late events** (`GapLocal.lean`, and `tight_events` in `Gap.lean`). So there are times `s` arbitrarily close to
   one, and events of positive probability known at time `s`, on which the evidence `Z_s` is close to one fixed
   point `z₀` and the conditional mean lies between `exp(-Y² / 2)` and twice that number. Here `√(1 - s) Y` is
   close to a fixed number `y₀ ≥ 0`, and `Y` is large. Two coordinates of `z₀` are nonzero and have different
   absolute values.
3. **Lower bound** (`GapLower.lean`, `gain_lower`). On such an event an optimal payoff gains at least as much as a
   threshold payoff in the best direction for its amplitude. Such a threshold payoff moves the evidence by
   about `ρ √(1 - s) Y` in that direction.
4. **Upper bound** (`GapTail.lean`, `GapIndep.lean`, `GapUpper.lean`, `GapPoint.lean`, `GapStep.lean`,
   `gain_upper`). Given an event of conditional probability about `exp(-Y² / 2)`, the increment of `B` leaves the
   ball of radius slightly above `√(1 - s) Y` only with a negligible contribution, and the increments of `A` keep
   their law under any payoff. Put `r = √(1 - s) Y (1 + δ) / (1 - δ)`, and let `T ≥ 0` bound, on the event `E`,
   the sum of the two moves divided by `r`, over every common direction in the ball. Then the two gains together are at
   most `(r T + K √(1 - s)) E(1_E F)`. The constant `K` depends on fixed bounds for `r` and for the evidence on the
   event, but not on `s`, `Y` or the event.
5. **No common direction** (`GapCalc.lean`, `no_common_best`, `exists_direction_gap`). A best direction is
   parallel to the gradient of `∏ cosh(a zᵢ)` at the point it leads to. The ratio `tanh(b x) / tanh(a x)`
   is strictly monotone in `x > 0`, so two amplitudes have no common best direction at `z₀`. This leaves a
   fixed positive deficit, a contradiction.

If the gap of `π` were zero, an optimal payoff for `L_π` would be optimal at `π`-almost every strength. Then `π`
would be a point mass (`mixture_gap_pos`). For `K` with two points this gives `Δ(K) > 0` (`brownianLoss_pos`).

## 5. From records to Brownian motion and back

The two regimes share one notion (`Grid.lean`): predictable weights that depend on the signs alone, are small, have
bounded energy and satisfy a law of large numbers. The weighted sums of the normalized price and of the
uncorrelated remainder of the sign (`ScorePair.lean`) are the discrete versions of `B` and `A`.

- **Limits of means** (`Stakes.lean`, `Grid.lean`, `WeakLimit.lean`, `PathLimit.lean`). The mean of
  `cos(φ + gains) exp(½ · quadratic variation)` changes little at each tick. This gives the characteristic
  functions of finitely many path values, and Lévy's theorem from Mathlib gives their weak limit. With bounds
  for exponential moments, means of continuous functionals of finitely many path values at times in `[0, 1]`, with
  exponential growth, converge, uniformly over compact sets of parameters (`limit_unif`). No tightness in path space
  is needed.
- **Trading rules reach the weighted means of a Brownian payoff, up to any given error** (`Trades.lean`,
  `rule_lower`, and `Down.lean`, `transfer_down`). Approximate `F - α` by a trigonometric integral, follow its stakes
  along the grid from capital `α`, and stop when the capital is close to `0` or `1`. Use the last ticks to bring the
  capital to `0` or `1`. Under the reference law this fails with a probability that is geometrically small in the
  number of last ticks. The weighted mean of the trading payoff is then eventually at least that of `F` minus the
  error, uniformly over compact sets of parameters.
- **No decision does better** (`Nulls.lean`, `rand_upper`, and `Up.lean`, `transfer_up`). Take a near-optimal dual
  pair `(q, G)`. If `q ≤ 0`, the bound `f ≤ 1` is enough. If `q > 0`, approximate `G` by a trigonometric integral
  against `A`. Along the grid, `q + G` becomes `q` plus predictable stakes on a centred score that is uncorrelated with
  the price. Stopped before it becomes negative, it is `q` times a null density. A randomized decision has mean at most
  `q α` against it, so its weighted mean is at most `q α + E (L - q - G)₊` up to a small error. This bounds all
  randomized decisions at once.

`Power.lean` combines the two transfers for a grid whose weight is close in mean to the likelihood ratio
(`Approx`). Take maps that converge to the identity uniformly on a compact set of positive strengths, and magnitude laws
that converge to the full-support law `ν`. For each such pair of sequences and each given error, both bounds hold from
some horizon on, uniformly over the strengths in the compact set. The rules in the lower bound do not depend on the
two sequences.

## 6. Fixed memory

`FixedGrid.lean` has one weight for each word. The number of visits to a word concentrates because words more
than `m` ticks apart are independent. `LRform.lean` writes the likelihood ratio as a product over words, and
`FixedLR.lean` compares its logarithm with that of `L_u` on every record (`fixed_log`). This gives closeness in
mean, uniformly over compact sets of positive strengths and over all magnitude laws (`fixed_LR`).

- **Average power** (`LawNet.lean`, `Average.lean`). Finitely many probabilities on `K` approximate all of them on
  bounded equicontinuous functions (`law_net`). The power functions `u ↦ E_u f` are equicontinuous, uniformly over
  all decisions `f`. So the bounds for finitely many probabilities give bounds for all `π` at once.
- **Loss** (`FixedLoss.lean`). The lower bound averages the loss of a decision against the probability that
  attains `Δ(K)`. The upper bound uses, for each error `ε > 0`, rules that reach the weighted means of the payoff
  from `exists_loss_payoff` up to `ε`.
- **Unknown magnitude law** (`Learn.lean`, `Attain.lean`). The first ticks are not traded, and their magnitudes give an
  empirical law. For a given horizon and a given empirical law, take stakes whose guaranteed quality is
  nearly the best possible, for all laws near the empirical one. The selection depends only on the early magnitudes, and the payoffs
  ignore these, so the two are independent under the reference law (`E0_split`). The theorem `learn`
  is used in both regimes.

## 7. Growing memory

Let `U_t` be the signed count of earlier matches of the word at tick `t`, and let `I_{s,t}` be the indicator that
the words at `s < t` agree. Then `U_t² = Σ_{s < t} I_{s,t} (1 + 2 S_s U_s)` (`Match.lean`, `mF_sq`).

- **Counts** (`Words.lean`, `Match.lean`, `Moments.lean`, `CountLLN.lean`). Under fair signs a word matches an earlier
  one with probability `2 ^ (-m)`, even if they overlap. For two pairs of words, each more than `m` ticks apart,
  the chance of two matches is at most the product of the chances, unless one pair is the other one shifted. This
  gives `E |Σ U_t² - h| = o(h)` (`count_lln`) and `Σ E U_t⁴ = o(h^{3/2})` (`count_four`). No condition on the number
  of visits to a word enters.
- **The grid** (`GrowGrid.lean`, `GrowOK.lean`) has one coordinate with the weight `U_t / √h`, set to zero on the
  first and last ticks, where `U_t` is too large, and where the energy is used up.
- **The likelihood ratio** (`GrowLR.lean`, `GrowUnif.lean`, `grow_LR`). It is a product over ticks. It is at least
  `exp(u z - u² / 2)` times `exp(-error)` on every record, where `z` is the evidence. Both have total mass close to
  one, so the lower bound is enough for closeness in mean.
- **The value** (`GrowValue.lean`, `gF_value`). For the weight `exp(u z - u² / 2)` in dimension one the optimal payoff
  is the indicator that `B₁` exceeds its upper `α` quantile. Its value is `Φ(Φ⁻¹(α) + ρ u)`. The payoff does not
  depend on `u`, so one family of rules serves all strengths (`Grow.lean`, `growing_memory_power`).

## 8. The threshold

Let `K` be a compact set of at least two positive strengths, let all memories be at least one, and let `n → ∞` and
`h → ∞`. If `m → ∞`, section 7 gives a vanishing loss for both classes (`Main.lean`, `grow_loss`). If `m` does not
tend to infinity, some value `m₀` occurs infinitely often (`exists_const_sub`), and `m₀ ≥ 1`. Along that subsequence
the smallest loss tends to `Δ(K) > 0` by sections 4 and 6, so it does not tend to zero (`memory_threshold`).

## Where the Lean proof differs from `proof.md`

| In `proof.md` | In Lean |
|---|---|
| Section 1, superhedging of a randomized test by a capital process | Not used. Null densities bound randomized decisions directly (`rand_upper`). |
| Section 1, conversion of fractional capital in the last ticks | `rule_lower`, under the reference law and against a weight decided before the last ticks. |
| Section 2, orthogonal decomposition of `L²` and weak compactness | `rep`, `payoff_iff`, `separation`, `strong_duality`. |
| Formula (1), closeness of the likelihood ratio at fixed memory | `fixed_LR`, with moved strengths in `Approx.moved`. |
| Formula (2), upper bound by weak limits of capital and projection | Replaced by `transfer_up`. |
| Formula (3), safe implementation of a simple integral | `rule_lower` and `transfer_down`. |
| Section 4, regret as a minimax | `exists_loss_payoff`, `exists_max_gap`, `min_close`. |
| Section 4, one rule for unknown `ν` by a finite cover of compact sets of laws | `learn`, with a choice of the best guaranteed quality in place of the cover. |
| Formulas (4) and (5), the dynamic value function and its optimality principle | Not used. `splice_thr` and `optimal_gain` change a payoff after time `s` directly. |
| Formulas (6) and (7), the gain over a short remaining time | `first_order_gain` for a conditional mean away from `0` and `1`, and `gain_lower` and `gain_upper` for a small one. |
| Section 5, strict concavity in the budget | Not used. Uniqueness follows from averaging (`payoff_average`). |
| Formulas (8) and (9), bounds for rapid capital changes | Not used. |
| Formula (10), steering the evidence while the capital stays near `α` | Replaced by `tight_events`, which uses late events with a small conditional mean. |
| Section 6, incompatible gradient directions | `no_common_best` and `exists_direction_gap`, at a positive radius as well as in the limit of radius zero. |
| Formula (11), moments of the counts | `count_lln`, `count_four`, `E0_mU_sq`. |
| Formula (12), the two log densities, and the comparison null | `grow_LR` for the alternative. The null comes from `transfer_up`. |
| Section 7, the smooth strategy built from the heat equation | Replaced by `transfer_down` applied to the threshold payoff `gF`. |
| Section 8, conclusion | `memory_threshold`. |
