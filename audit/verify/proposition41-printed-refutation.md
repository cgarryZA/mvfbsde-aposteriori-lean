# Check of the refutation of Proposition 4.1 as printed

`python3 audit/verify/detector_mc.py` (14 November 2026; numpy, about ten seconds). The script
re-implements the field of `LevelSign`, the drift `detDrive`, the thresholds and the scheme (2.1)
for the hidden forward component from their mathematical definitions, with integer times so
that levels, slots and phases are exact. It is a check of the mechanism, not of the Lean
statement; whether `PaperSpec.time_error` says what the paper prints is the business of its
review.

| Check | Result |
|---|---|
| Left Riemann sums of `detDrive` on `64^K` steps, `K = 2, 3, 4` | `0.0625 = detSum(2)` each |
| Integral of `detDrive` over `[0, 1/2]` (400 000 samples) | `0.08340 ± 0.00013`; `1/12 = 0.08333` |
| Steps whose diffusion term reads beyond the current step, `N = 64²` | `0` |
| Value of `x₂` at `t = 1/2` on `N = 64²` | `-0.9375 = -1 + detSum(2)` |
| Mean of `x̄₂(1) - x₂_N` on `N = 64²`, 4000 paths | `0.0399` (minimum `0.0359`); bound of the Lean proof `0.0125` |

Not checked: the grids `64^5` and beyond (about `10^9` steps), where the bound `2^J 𝔼|G| / 64`
grows; the Lean proof covers them.

# Check of the refutation of Lemma A.3 as printed

`python3 audit/verify/lemmaA3_mc.py` (14 November 2026; numpy, a few seconds). The script
re-implements the generator of level `K`, the solution of (1.1) and the tuple
`(X^π, Y^π, 0, M^π)` from their mathematical definitions.

| Check | `N = 64²`, 2000 paths | `N = 64³`, 40 paths |
|---|---|---|
| Largest residual of the forward equation of (2.1) | `2.8e-16` | `5.6e-16` |
| Largest residual of the backward equation of (2.1) | `1.1e-15` | `1.4e-15` |
| Terminal condition `Y^π_N - X^π_N` | `0` | `0` |
| Sample mean of `ΔM` over the odd steps of the window | `-4.4e-06` | `-2.5e-07` |
| Sample mean of `ΔM ΔW` (scale of `|ΔM ΔW|`) | `-5.6e-08` (`3.5e-05`) | `-4.1e-10` (`2.5e-07`) |
| `X_{1/2}` of the solution of (1.1) | `0` | `0` |
| Left side of the inequality | `4.04` | `7.63` |
| Right side without the term `C(ω̄(τ)² + R_π)`, `C = 1` | `0.134` | `0.055` |
| Lower bound of the Lean proof for the left side | `0.637` | `2.55` |

The term `C(ω̄(τ)² + R_π)` is at most `66 C`; the left side passes it from `K = 6` on (not
simulated: `64^6` steps).
