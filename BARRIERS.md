# Formalization status (`MartingalePowerUnknownTickSizesSynthesis`)

**Barriers: 0 of 8 compared theorems. External hypotheses: 0.**

All eight compared theorems of `Challenge.lean` are proved in Lean from Mathlib alone. No published result is taken
as a hypothesis, no computation is left outside the kernel, and `native_decide` is not used. `Verify.lean`
prints the axioms of the listed library declarations: at most `propext`, `Classical.choice` and `Quot.sound`.

| # | Compared theorem | Status | Module that proves it |
|---|---|---|---|
| 1 | `ratio_mem_Ioo` | proved, unconditional | `ScorePair` |
| 2 | `memory_threshold` | proved, unconditional | `Main` |
| 3 | `growing_memory_power` | proved, unconditional | `Grow` |
| 4 | `brownian_optimizer_and_duality` | proved, unconditional | `Binary` |
| 5 | `fixed_memory_average_power` | proved, unconditional | `Average` |
| 6 | `fixed_memory_loss` | proved, unconditional | `FixedLoss` |
| 7 | `mixture_gap_pos` | proved, unconditional | `Gap` |
| 8 | `fixed_memory_attainment` | proved, unconditional | `Attain` |

## What Mathlib does not have, and how the proof does without it

- **Existence of Brownian motion.** Mathlib defines real Brownian motion but does not construct one. The package
  builds one from an isonormal Gaussian map and dyadic interpolation, and then any finite number of independent
  copies, on a probability space in any universe.
- **Stochastic integrals.** The statements use mean-square limits of elementary integrals. The package proves
  which square-integrable functions of the paths are such limits. This replaces the martingale representation
  theorem.
- **Martingale central limit theorem.** The package proves the case it needs with characteristic functions, along
  weights that depend on the signs only.

## Limits of the statements

- The power and loss limits come with no rate of convergence and no error bound for a given horizon.
- `V(π)` and `Δ(K)` are given by Brownian optimization problems, with no closed form at fixed memory.
- The magnitudes are independent of the signs and drawn from one fixed law that gives positive probability to
  every element of a known finite set of at least two positive numbers.
