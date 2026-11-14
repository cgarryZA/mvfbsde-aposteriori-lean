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
