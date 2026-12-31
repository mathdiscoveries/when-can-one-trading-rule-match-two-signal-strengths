# When can one trading rule match two signal strengths? (Lean 4)

> **Disclosure:** Generated and checked by AI systems. No human mathematician has yet refereed the proof.

Suppose the direction of the next price move depends on the pattern of the last `m` directions, in a way that
nobody knows, and with a strength that nobody knows. A trader starts with a small capital `α`, never goes into
debt, and wants to end with at least `1`. Take a compact set of at least two positive strengths and pattern lengths
`m ≥ 1`, and let both the horizon `n` and the mean pair count `h` defined below tend to infinity. This package proves
that a single rule can be as good as the best randomized decision at every strength in the set, with vanishing worst
loss, exactly when the pattern length `m` tends to infinity. For every fixed `m ≥ 1` it gives the exact limit of the
unavoidable loss.

## Definitions

`R` is a finite set of at least two magnitudes, all positive. `ν` is a probability law on `R` that gives every
magnitude positive probability, and `0 < α < 1`.

- A **record** has `m` initial signs, then `n` ticks. Each tick has a magnitude `R_t` in `R` and a sign `S_t`, and
  the price moves by `X_t = R_t S_t`. The word at tick `t` is the list of the `m` signs before it.
- Under a **null law** each `X_t` has conditional mean zero given the past. Nothing else is assumed.
- Under the **alternative** with noise mean `θ`, the `m` initial signs and the hidden signs `H_w`, one for each word
  `w`, are mutually independent fair signs. For the word `w` at `t`, `S_t` is `H_w` times a fresh independent sign of
  mean `θ`. The magnitudes are independent draws from `ν`, independent of all the signs.
- `h = n (n - 1) / (2 · 2^m)` is the mean number of pairs of ticks with equal words under fair signs. The
  **strength** is `u = θ² √h`.
- A **trading payoff** is the indicator that the capital is at least `1` after `n` ticks. The capital starts at
  `α`, the stakes depend on the past only, and the capital is nonnegative at every time on every record.
- A **randomized decision** is a function of the record with values in `[0, 1]` and mean at most `α` under every
  null law. Every trading payoff is one.
- `β_trade(u)` and `β_rand(u)` are the largest powers at strength `u` in the two classes. The power is the mean
  under the alternative.
- `d_trade(K)` and `d_rand(K)` are the smallest worst-case losses: the infimum, over one payoff `f` of the class,
  of the supremum over `u` in `K` of `β_rand(u)` minus the power of `f` at `u`.
- `ρ = μ / √v`, with `μ` the mean and `v` the second moment of the magnitude. `Φ` is the standard normal
  distribution function.

For a fixed memory `m`, put `D = 2^m`. Let `B` and `A` be independent standard `D`-dimensional Brownian motions, and
`Z₁ = ρ B₁ + √(1 - ρ²) A₁`.

- `L_u(z) = exp(-D a² / 2) ∏ cosh(a z_i)` with `a = √(u √(2 / D))`, and `L_π` is its average over `u ∼ π`.
- `V(π)` is the largest `E [F L_π(Z₁)]` over all `F = α + ∫₀¹ b_t · dB_t` with `0 ≤ F ≤ 1` almost surely, where `b` is
  square-integrable and predictable for the joint filtration of `B` and `A`. `V(u)` is the value at the point mass
  at `u`.
- `Δ(K)` is the largest gap `∫ V(u) dπ(u) - V(π)` over the Borel probabilities `π` on `K`.

## The eight theorems

All eight compared theorems of `Challenge.lean` are proved. Their names are listed in `comparator.json`, and
`Solution.lean` exports the proofs. No cited result is assumed.

1. `ratio_mem_Ioo`. **The correlation of price and sign.** Let `R` be a finite set of at least two magnitudes, all positive, and let `ν` be a probability law on `R` that gives every magnitude positive probability. Then `ρ = μ / √v` satisfies `0 < ρ < 1`.
2. `memory_threshold`. **The memory threshold.** Let `R` be a finite set of at least two magnitudes, all positive, let `0 < α < 1`, let `ν` be a full-support law on `R`, and let `K` be a compact set of positive strengths with at least two points. First, take any memories `m ≥ 1` and horizons `n` with `n → ∞` and `h → ∞`. Then `d_trade(K) → 0` if and only if `m → ∞`, and `d_rand(K) → 0` if and only if `m → ∞`. Second, for each fixed `m ≥ 1`, as `n → ∞`, both `d_trade(K)` and `d_rand(K)` converge to `Δ(K)`, and `Δ(K) > 0`. Here `B` and `A` are any independent standard `2^m`-dimensional Brownian motions on any probability space.
3. `growing_memory_power`. **Growing memory.** Let `R` be a finite set of at least two magnitudes, all positive, and let `0 < α < 1`. There is one family of admissible stakes, depending on `R`, `α`, `m` and `n` only, with the following property for every full-support law `ν` on `R` and all sequences with `m → ∞`, `n → ∞` and `h → ∞`. Its power, `β_trade(u)` and `β_rand(u)` all converge to `Φ(Φ⁻¹(α) + ρ u)`, uniformly over `u` in each compact set of positive strengths. They converge to `Φ(Φ⁻¹(α) + ρ τ)` along all noise means `0 < θ < 1` with `θ² √h → τ`, for `0 < τ < ∞`.
4. `brownian_optimizer_and_duality`. **The Brownian optimizer and the dual formula.** Let `0 < ρ < 1`, `0 < α < 1` and `m ≥ 1`, and let `π` be a Borel probability on a compact set of positive strengths. The maximum `V(π)` is attained. The optimizer is unique up to null sets and takes only the values `0` and `1`, almost surely. Moreover `V(π)` is the infimum of `q α + E (L_π(Z₁) - q - ∫₀¹ g_t · dA_t)₊` over real `q` and square-integrable `g` that are predictable for the joint filtration of `B` and `A`. Here `B` and `A` are any independent standard `2^m`-dimensional Brownian motions on any probability space.
5. `fixed_memory_average_power`. **Best average power at fixed memory.** Let `R` be a finite set of at least two magnitudes, all positive, let `0 < α < 1`, let `ν` be a full-support law on `R`, let `m ≥ 1` be fixed, and let `K` be a compact set of positive strengths. Let `s_n` be Borel maps that converge to the identity uniformly on `K`, for example `s_n(u) = u`. As `n → ∞`, the largest power averaged over the strengths `s_n(u)`, `u ∼ π`, converges to `V(π)`, for trading payoffs and for randomized decisions. The convergence is uniform over all Borel probabilities `π` on `K`. Here `B` and `A` are any independent standard `2^m`-dimensional Brownian motions on any probability space.
6. `fixed_memory_loss`. **Exact loss at fixed memory.** Let `R` be a finite set of at least two magnitudes, all positive, let `0 < α < 1`, let `ν` be a full-support law on `R`, let `m ≥ 1` be fixed, and let `K` be a nonempty compact set of positive strengths. The largest gap `Δ(K)` is attained by a Borel probability on `K`. It is zero if `K` is one point and strictly positive if `K` has at least two points. As `n → ∞`, `d_trade(K)` and `d_rand(K)` converge to `Δ(K)`. This also holds if every strength `u` in `K` is replaced by `s_n(u)`, for Borel maps `s_n` that converge to the identity uniformly on `K`. Here `B` and `A` are any independent standard `2^m`-dimensional Brownian motions on any probability space.
7. `mixture_gap_pos`. **Every genuine mixture of strengths has a strict gap.** Let `0 < ρ < 1`, `0 < α < 1` and `m ≥ 1`, and let `π` be a Borel probability on a compact set of positive strengths that is not a point mass. Then `∫ V(u) dπ(u) - V(π) > 0`. Here `B` and `A` are any independent standard `2^m`-dimensional Brownian motions on any probability space.
8. `fixed_memory_attainment`. **Attainment without knowing the magnitude law.** Let `R` be a finite set of at least two magnitudes, all positive, let `0 < α < 1` and `m ≥ 1`, and let `K` be a nonempty compact set of positive strengths. First, there is one family of admissible stakes, depending on `R`, `α`, `m`, `n` and `K` only, whose worst loss over `K` converges to `Δ(K)` as `n → ∞`, for every full-support law `ν` on `R`. Second, for every Borel probability `π` on `K` there is one family of admissible stakes, depending on `R`, `α`, `m`, `n` and `π` only, whose average power converges to `V(π)` as `n → ∞`, for every full-support law `ν` on `R`. The same families work if every strength `u` in `K` is replaced by `s_n(u)`, for all Borel maps `s_n` that converge to the identity uniformly on `K`. Here `B` and `A` are any independent standard `2^m`-dimensional Brownian motions on any probability space.

The second theorem is the headline. All statements about records are limits. They give no rate of convergence.

## How the proof goes

**Fixed memory.** Take the reference law with independent fair signs and independent magnitudes of law `ν`. Under it,
finite collections of weighted sums of the price moves, and of the part of the sign that is uncorrelated with the
price, converge in distribution to the corresponding values of `B` and `A`. The likelihood ratio of the alternative is
close in mean to `L_u` evaluated at the discrete version of `Z₁`. For every Brownian payoff and every given error
there are trading rules whose power at strength `u` is eventually at least the mean of the payoff against `L_u(Z₁)`
minus the error. In the other direction, take a pair `(q, g)` in the dual formula. If `q > 0`, start at `q` and add the
gains that correspond to `g`. This process, stopped before it becomes negative and divided by `q`, gives a null law,
and that bounds all randomized decisions at once. If `q ≤ 0`, the bound is direct. So the best average power converges
to `V(π)`. A separation argument then identifies the limit of the smallest worst-case loss with the largest gap
`Δ(K)`.

**The gap is strict.** An optimal Brownian payoff takes only the values `0` and `1`. Suppose one payoff were optimal
at two strengths. Shortly before time one there are events on which its conditional mean is very small. On such an
event it has to move the evidence in the best direction for both strengths. The best directions are different, so
this is impossible.

**Growing memory.** Under the same reference law, let `U_t` be the signed count of earlier occurrences of the word at
tick `t`. As `m`, `n` and `h` tend to infinity, the sum of `U_t²` divided by `h` converges to one in mean, with no
condition on the number of visits to a word. The experiment then looks like a Gaussian one in dimension one. There the
best payoff is the indicator that `B₁` exceeds its upper `α` quantile, at every positive strength.

**Unknown magnitude law.** The rule does not trade on the first ticks. It uses their magnitudes to estimate `ν`.

## Layout

- `Challenge.lean`: the definitions and the eight statements. `Solution.lean`: the proofs of the same statements.
- `MartingalePowerUnknownTickSizesSynthesis/`:
  - `Defs.lean`: the definitions, with the same text as in `Challenge.lean`.
  - `Isonormal.lean`, `Chaining.lean`, `BrownianExistence.lean`: Brownian motions exist.
  - `Gauss.lean`, `GaussMoments.lean`, `Normal.lean`, `MeanSquare.lean`: Gaussian calculus.
  - `TrigTotal.lean`, `Rep.lean`, `Ito.lean`, `ItoChar.lean`, `Payoff.lean`: which functions are stochastic integrals.
  - `Separation.lean`, `Weights.lean`, `Duality.lean`, `Value.lean`, `Loss.lean`: the dual formula and the largest gap.
  - `Splice.lean`, `Incr.lean`, `Threshold.lean`, `Gain.lean`, `Late.lean`, `Moves.lean`, `FirstOrder.lean`, `Undecided.lean`, `Binary.lean`: the optimizer is binary and unique.
  - `GapCalc.lean`, `GapTail.lean`, `GapIndep.lean`, `GapLow.lean`, `GapLower.lean`, `GapUpper.lean`, `GapPoint.lean`, `GapStep.lean`, `GapLocal.lean`, `Gap.lean`: the strict gap.
  - `Ref.lean`, `Stakes.lean`, `Grid.lean`, `WeakLimit.lean`, `PathLimit.lean`, `ScorePair.lean`, `TrigList.lean`: from records to Brownian motion.
  - `Trades.lean`, `Down.lean`, `Nulls.lean`, `Up.lean`, `Power.lean`: trading rules and null laws from Brownian payoffs and dual pairs.
  - `Words.lean`, `Match.lean`, `Moments.lean`, `CountLLN.lean`, `GrowGrid.lean`, `LRform.lean`, `GrowOK.lean`, `GrowLR.lean`, `GrowUnif.lean`, `GrowValue.lean`, `Grow.lean`: growing memory.
  - `FixedGrid.lean`, `FixedLR.lean`, `LawNet.lean`, `Average.lean`, `FixedLoss.lean`: fixed memory.
  - `Learn.lean`, `Attain.lean`: one rule for every magnitude law.
  - `Main.lean`: the memory threshold.
  - `Sanity.lean`: examples for the hypotheses and tests of the definitions.
  - `Verify.lean`: the axioms of the listed declarations.

`Verify.lean` prints the axioms of 1069 explicitly listed declarations, 979 in the library and 90 in `Sanity.lean`.
Of these, 871 are theorems and the others are definitions. None uses an axiom other than `propext`,
`Classical.choice` and `Quot.sound`. The library has no `sorry` and no `native_decide`. `Challenge.lean` has one
`sorry` for each of the eight statements, as the comparison expects.

## Prior Work and Antecedents

- Diego Martinez-Taboada, Aaditya Ramdas, *[Gaussian-efficient testing by betting on the mean of bounded data](https://arxiv.org/abs/2608.21694)*. Betting tests for the mean of bounded data, with a stake that follows a limiting Gaussian experiment. It has no pattern length and no comparison of two signal strengths.
- Tim Leung, Qingshuo Song, Jie Yang, *[Outperformance Portfolio Optimization via the Equivalence of Pure and Randomized Hypothesis Testing](https://arxiv.org/abs/1109.5316)*. Links the probability of beating a benchmark by trading to randomized testing, with a dual formula, under one real-world law.
- Kei Takeuchi, Masayuki Kumon, Akimichi Takemura, *[Multistep Bayesian strategy in coin-tossing games and its application to asset trading games in continuous time](https://arxiv.org/abs/0802.4311)*, Stochastic Analysis and Applications 28 (2010), 842-861. Betting strategies that use the last k outcomes. The criterion is the growth rate of capital. Here it is power at a fixed level.
- Michał Barski, *[Asymptotic pricing in large financial markets](https://arxiv.org/abs/1512.06582)*, Mathematical Methods of Operations Research 66 (2007), 1-20. Quantile prices along a given sequence of markets. Signal strength and memory do not occur.
- Andrew L. Rukhin, *[Distribution of the number of words with a prescribed frequency and tests of randomness](https://doi.org/10.1239/aap/1037990953)*, Advances in Applied Probability 34 (2002). Optimal linear tests of randomness based on word counts. Only the abstract was read.
- Eugenio Clerico, *[On the optimality of coin-betting for mean estimation](https://arxiv.org/abs/2412.02640)*. Describes all admissible e-variables and e-processes for the mean of a bounded variable. It does not treat the power at two strengths.
- Pengsheng Ji, Michael Nussbaum, *[Sharp adaptive nonparametric testing for Sobolev ellipsoids](https://arxiv.org/abs/1210.8162)*. Uses the fact that the best tests against two Gaussian alternatives can differ. The adaptation there is to the size of an ellipsoid.
- Yuri I. Ingster, *[Adaptive detection of high-dimensional signal](https://doi.org/10.20347/wias.preprint.514)*, WIAS Preprint 514 (1999). Equation (2.1) gives the same likelihood at unit mixing mass. Theorem 3.1 treats adaptation as the Gaussian dimension grows.
- Sid Browne, *[Reaching goals by a deadline: digital options and continuous-time active portfolio management](https://doi.org/10.1239/aap/1029955147)*, Advances in Applied Probability 31 (1999). Maximizes the probability of reaching a goal by a deadline. For one stock with constant coefficients the best policy does not depend on the drift. Only the abstract was read.
- Philipp Ketz, Adam McCloskey, Jan Scherer, *[Numerical Analysis of Test Optimality](https://arxiv.org/abs/2512.19843)*. A numerical method that checks whether a given test is close to a power envelope.
- Valeriy A. Voloshko, Anton I. Trubey, *[On the power of tests of multidimensional discrete uniformity used for statistical analysis of random number generators](https://doi.org/10.33581/2520-6508-2022-1-26-37)*, Journal of the Belarusian State University. Mathematics and Informatics 2022, no. 1, 26-37 (in Russian). Asymptotic power of two given tests against Markov chains of a fixed order. Only the abstract was read.
- Graham Elliott, Ulrich K. Müller, Mark W. Watson, *[Nearly optimal tests when a nuisance parameter is present under the null hypothesis](https://doi.org/10.3982/ECTA10535)*, Econometrica 83 (2015), 771–811. Lemma 1 bounds weighted average power by mixing null distributions.
- Hans Föllmer, Peter Leukert, *[Quantile hedging](https://doi.org/10.1007/s007800050062)*, Finance and Stochastics 3 (1999), 251–273. The author manuscript reduces the expected success ratio problem to superhedging a fraction of a claim.
- Erhan Bayraktar, Gu Wang, *[Quantile hedging in a semi-static market with model uncertainty](https://arxiv.org/abs/1408.4848)*, arXiv:1408.4848. Proposition 3.1 relates quantile hedging to a reduced claim under model uncertainty.
- Lei Li, Yuexiao Dong, *[Minimax regret and monotone optimality in multiple testing](https://arxiv.org/abs/2611.03155)*, arXiv:2611.03155. Theorem 1 gives a positive minimax regret in a Gaussian multiple testing problem with population-specific benchmarks.
- Yu. I. Ingster, *[Adaptive detection of a signal of growing dimension. I](https://openalex.org/W7248654848)*, Mathematical Methods of Statistics 10 (2001), 395-421. By its title it is related to the direction in which the memory tends to infinity. The text was not read.
- Yu. I. Ingster, *[Adaptive detection of a signal of growing dimension. II](https://openalex.org/W7248471011)*, Mathematical Methods of Statistics 11 (2002), 37-68. By its title it is related to the direction in which the memory tends to infinity. The text was not read.
- Rémy Degenne, David Ledvinka, Etienne Marion, Peter Pfaffelhuber, *[Formalization of Brownian motion in Lean](https://arxiv.org/abs/2511.20118)*. An independent Lean 4 construction of Brownian motion, in the [brownian-motion](https://github.com/RemyDegenne/brownian-motion) project. The package shares no code with it.

## Relation to these works

Ingster studies when one test can adapt to an unknown signal in a Gaussian vector of growing dimension. His
results may overlap with the direction in which the memory tends to infinity. The other direction and the exact loss
at fixed memory concern a fixed dimension. Browne maximizes the probability of reaching a goal by a deadline, and
Leung, Song and Yang relate this problem to randomized testing. In both, the law under which success is measured is
known. Takeuchi, Kumon and Takemura bet on patterns of the last outcomes and measure the growth of capital.

The search log `sources/litsearch.md`, under "Not searched", names Ingster and Suslina together for "Adaptive
detection of a signal of growing dimension" I and II (2001, 2002) and for their 2003 Springer monograph. The two
articles are by Yu. I. Ingster alone, as zbMATH Open lists them. The monograph, *Nonparametric Goodness-of-Fit Testing
Under Gaussian Models*, is by Yu. I. Ingster and Irina A. Suslina. None of the three texts was read.

The written proof `sources/proof.md` is kept as it was checked. The paper corrects two of its sentences. In its
Section 3, the variables in "expectations against bounded variables" must be uniformly bounded. In its Section 6, "any
strictly earlier deterministic time" must leave out time zero.

## Verification

```sh
lake exe cache get
lake build MartingalePowerUnknownTickSizesSynthesis Challenge Solution
lake env lean MartingalePowerUnknownTickSizesSynthesis/Verify.lean
```

Companion page: https://mathdiscoveries.org/results/when-can-one-trading-rule-match-two-signal-strengths

Note: `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from the audited source file to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, and `source_sha256` is the digest of the source file before reader-copy edits. A Lean file whose comments changed after an earlier audit, with its Lean code unchanged, also carries its digest at that audit. `per_file_sha256` in `receipt.json` lists only Lean files, as shipped; for the other files named in `READER_CHECKSUMS.json`, that list is the source.
