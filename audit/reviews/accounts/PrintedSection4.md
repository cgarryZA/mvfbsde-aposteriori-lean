# Account: the printed clauses of Lemma A.2, Section 4 and Lemma A.3 without adaptedness

The statement author's account of the refutations (and the open cases) of the printed clauses that
omit adaptedness of the coefficients in Lemma A.2, Proposition 4.1, Theorem 4.2, Corollary 4.3,
Remark 4.3 and Lemma A.3 (issue #15, issue #11). The propositions themselves are unchanged; each
refutation is a theorem whose type is `¬ PaperSpec.<name>`. No review marker.

## Lemma A.2, `lemma_stab_a_priori_exp_uniform`: refuted

`MVFBSDE.Acceptance.lemma_stab_a_priori_exp_uniform_admissible`
(`MVFBSDEContinuous/Acceptance/LemmaA2Printed.lean`).

**What the clause says.** For `G, β₁, β₂, L` there is `C` such that for every space, filtration,
`T`, pair of generators (the first with (H.1) for these constants), grid, `λ₀`, sources, initial
values, driving martingale, pair of solutions of (2.3) and every `ε₁, ε₂, ε₃ > 0` the estimate holds
with `C`. The constant comes before the grid and the `ε`'s.

**The instance.** The completed Wiener space with the augmented Brownian filtration
(`exists_complete_setting`), `T = 1`, `d = 1`, both generators `futureCoupling S` (`b = -y`, `σ = -z
+ c(ω, t) y`, `f = x`, `g = x`, `c` a weighted sign of the increment of the current step of every
prime grid), which satisfies (H.1) with `G = I_1`, `α = 1`, `β₁ = β₂ = 1/2`, `L = 2` and is not
adapted (`printed_refutations_setting`); zero sources, the initial value `0` twice, `λ₀ = 1`, the
sign walk on a prime grid `π_p`, `p ≥ 64`, and the two solutions `designTuple p` and `0` of (2.1),
the instance of the refutation of Corollary 2.2.

**The argument.** With one generator, zero sources and one initial value, all the difference terms
(`db, dσ, df, dg`, `ξ₀ - ξ₀'`) vanish. Take `p ≥ 4C + 64`, so `C τ_p ≤ 1/4`, and `ε₂ = ε₃ = 1/4`,
`ε₁ = x_p² / (4 (y_0² + 1))` (chosen after the solutions, as the printed order allows). Everything
is deterministic, and the estimate becomes the real inequality `x_p² + Q/2 ≤ ε₁ y_0² + x_p²/4 + Q/4
+ C τ_p Q ≤ x_p²/2 + Q/2` with `Q = ∑_i (x_i² + y_i²) τ_p`, which contradicts `x_p > 0`
(`designX_last_pos`).

**Paper's class.** Complete space, complete right-continuous filtration, coefficients jointly
measurable with (H.1); Lemma A.2 is a discrete lemma and asks no more of the driver than to be a
driving martingale, which the sign walk is. No Lean junk value is used: all quantities are finite
sums of squares of real numbers.

## The Section 4 instance (common to the six refutations below)

`MVFBSDEContinuous/Examples/LevelSign.lean`, `Examples/HiddenGrowth.lean`,
`Examples/ClipGrowth.lean`, `Acceptance/Section4Printed.lean`,
`Acceptance/Section4PrintedLoss.lean`; admissibility collected in `section4_printed_setting` and
`section4_printed_loss_setting`.

**Why the Sections 2–3 refutations do not transfer.** They read the increment of the current step
through a coefficient that is discontinuous in time (prime grids), or drive (2.1) by a sign walk.
Section 4 asks (H.2), a deterministic modulus of continuity in time uniform in the state and the
law, and drives (2.1) by the grid values of one Brownian motion.

**The field.** `c = S.levelSign` is built from levels `k ≥ 1`: level `k` lives on the window `[1 -
2^{-k}, 1 - 2^{-k-1})`, has amplitude `2^{-k}` and profile `|sin(π N_k t / 2)|`, `N_k = 64^k`, times
the sign of the Brownian increment over the odd step of the pair of steps of `π_{N_k}` containing
`t`. The profile vanishes at every even point of `π_{N_k}` (where the sign may change) and at both
window ends. Facts proved for every `ω` (not only almost surely):

- joint measurability in `(ω, t)`; `|c| ≤ 1/2`;
- `|c(t) - c(s)| ≤ ω̄(|t - s|)` with the deterministic `ω̄(h) = sup_k 2^{1-k} min(2, 2 N_k h)`,
  monotone, `ω̄(0) = 0`, continuous at `0` (amplitudes `→ 0`, each level Lipschitz);
- on `π_{N_K}` at every grid index `j ≥ N_K (1 - 2^{-K})`: `c(t_j) ΔB_j = e_j |ΔB_j|`, with `e_j =
  2^{-K}` at the odd `j` of the window of level `K` and `e_j = 0` otherwise (at later grid times the
  finer levels' profiles vanish because `π_{N_K} ⊂` the even points of `π_{N_k}`).

So one fixed coefficient reads the current increment on infinitely many grids while keeping a
deterministic time modulus; on the grid `π_{N_K}` it is non-adapted ("junk") only at grid times
before the window of level `K`, where the counterexamples keep the affected state at `0`.

**The generators.** `hiddenGrowth c` (`n = 2`, `m = d = 1`, `G = (1 0)`): `b = -G^* y`, `σ = -G^* z
+ (c(ω, t) κ(x₂) + z) e₂`, `f = 0`, `g = 0`, `κ` the clip to `[-1, 1]`. (H.1)(1) holds with `α = 0`,
`β₁ = 1`, `β₂ = 0` (here `m < n`, so `β₁ > 0` is required and `α = 0` is allowed) because the second
row of `σ` is orthogonal to the range of `G^*`; (H.1)(2) with `L = 3`; (H.1)(3) since the
coefficients vanish at `0`. `clipGrowth c` (`n = m = d = 1`): `b = 0`, `σ = -z + c κ(x)`, `f = x`,
`g = x`, (H.1) with `G = 1`, `α = 1`, `β₁ = 0`, `β₂ = 3/4`, `L = 2`. Both satisfy (H.2) with `ω̄`
(the time dependence is `(c(t) - c(s)) κ(·)` with `|κ| ≤ 1`, uniform in the state). Neither is
adapted (`not_levelGen_isAdapted`, `not_clipGen_isAdapted`: at `t = 33/64` the coefficient is
`sgn⁺(B_{34/64} - B_{33/64})/2`). For `ξ₀ = 0` the zero triple solves (1.1), so `R_π = 0`; the
continuous solution is genuine.

**Reading choices.** `T = 1`; the space is the completed Wiener space with trivial `𝓕₀`
(`exists_complete_setting`), the filtration the augmented Brownian one; quantifiers as printed (the
space, the generator, `ω̄`, the solution and, where present, the trial families are fixed before `C`
and `N₀`); for every `C, N₀` a level `K` with `N_K ≥ N₀` is chosen. All quantities are finite or
bounded from below by explicit finite ones; no junk value of Lean enters.

## Theorem 4.2, `efficient_T` and `a_posterior_conts_errGrid`: refuted

`efficient_T_admissible`, `a_posterior_conts_errGrid_admissible`. The triple is `X̂ = (0, x̂)`, `Ŷ =
0`, `Ẑ = 0` with `x̂_i = 0` for `i ≤ j₀ = N_K - 32^K`, `x̂_{j₀+1} = 1`, `x̂_{i+1} = x̂_i + e_i
|ΔB_i|` after: adapted and square integrable, so in `𝒮_N^0`. Its forward residual is exactly the
jump `1` (the drift `c κ(x̂) ΔB = e |ΔB|` is followed exactly, and before `j₀` the state is `0`),
all other terms of `ℰ_π` vanish: `ℰ_π ≤ 1`. Its error at `t_{N-1}` is at least `(𝔼 x̂_{N-1})² ≥
(2^{K-2} 𝔼|G|)²` (`2^{5K-2}` odd steps, each `2^{-K} √τ 𝔼|G|`); the right side is at most `C (16 + 0
+ 1)`. The bound of `ℰ_π` by `ERR_π` (the clause's second half) is not used.

## Corollary 4.3, `deep_bsde` and `deep_bsde_constant_dependence`: refuted

`deep_bsde_admissible`, `deep_bsde_constant_dependence_admissible`. Trial families `𝒴_N = {0}`,
`𝒵_{N,i} = {√N 1{i = kick N} e}` with `kick N = N - 32^{⌊log₆₄ N⌋}` (equal to `j₀` on `π_{N_K}`):
measurable, constant, so of linear growth. The Deep BSDE output has `Ŷ_N = √N ΔB_{j₀}` (terminal
loss `1`) and the hidden component `v` is kicked to `√N ΔB_{j₀}` and then grows: `|v_{l+1}| = |v_l|
+ e_l min(|v_l|, 1) |ΔB_l|`. With `F = min(√N |ΔB_{j₀}|, 1)`, measurable for `𝔽_{t_{j₀+1}}` and
independent of the later increments, `𝔼|v_{N-1}| ≥ 2^{K-2} 𝔼 min(|G|, 1) 𝔼|G|`. For the constant
clause the constants `T = 1`, `α = 0`, `β₁ = 1`, `β₂ = 0`, `L = 3` and the spectral norms of `G` are
fixed first; the same instance then defeats every `C`.

## Remark 4.3, `rmk43_euler`: refuted

`rmk43_euler_admissible`. Same output, against the zero solution of (2.1) (`IsSolution`, since the
coefficients vanish at `0`); the right side is `C (0 + ∑_i |Ẑ_i|² τ_N + 0) = C`. The printed
constant comes before `N` (no threshold), as stated.

## Remark 4.3, `rmk43_loss`: refuted

`rmk43_loss_admissible` (one-dimensional `clipGrowth`, since `g` must see the growing state).
Singleton trial families as above. After the kick `X̂_{j₀+1} = -√N ΔB_{j₀}`, `Ŷ_{j₀+1} = √N
ΔB_{j₀}`, `X̂` keeps its sign and moves away from `0`, and `Ŷ_N = √N ΔB_{j₀} - τ ∑ X̂_l`; so `Ŷ_N`
and `-X̂_N` have the sign of `ΔB_{j₀}` and `|Ŷ_N - X̂_N| ≥ |X̂_N|`. The estimator of the output is
at least its terminal loss `≥ (2^{K-2} 𝔼 min(|G|, 1) 𝔼|G|)²`; the right side is at most `C (16 + 0 +
1)` since `𝔼|Ŷ_0 - Y_0|² + ∑ 𝔼|Ẑ_i - Z̄_i|² τ = 1`. The refutation uses the second conjunct (the
bound); the first (the equality of the two infima) is not used.

## Proposition 4.1, `time_error` and `time_error_constant_dependence`: refuted

`time_error_admissible`, `time_error_constant_dependence_admissible`
(`MVFBSDEContinuous/Acceptance/Proposition41Printed.lean`); the setting is
`proposition41_printed_setting`. Written 14 November 2026.

**What had to be found.** The statement quantifies over the solutions of (2.1) only, which are
adapted. With one coefficient fixed before `N` and obeying (H.2), the field `S.levelSign` is not
adapted at the grid times of `π_{N_K}` that lie in the windows of the coarser levels, and an
adapted solution forces the state it multiplies to vanish there. So the kick must be switched on
by something that tells the grids apart, vanishes on the continuous solution, and is itself fixed
before `N`.

**The generator** (`detGen S = gatedGrowth S.levelSign detDrive detThrAt`, `n = 2`, `m = d = 1`,
`G = (1 0)`, `T = 1`, initial value `(0, -1)`): the visible rows are those of `hiddenGrowth`
(`b₁ = -y`, `σ₁ = -z`, `f = g = 0`); the hidden row has `b₂ = detDrive(t)` and
`σ₂ = -c(ω, t) γ(θ_k - x₂)`, `c = S.levelSign`, `k` the level of `t`, `γ(u) = max(0, min(1, u))`,
`θ_k = -1 + detSum(⌊(k+1)/3⌋ + 2)`, `detSum(j) = 1/12 - 4^{-j}/3`.

- `detDrive` is deterministic: on the slot `[1/2 - 2^{-j}, 1/2 - 2^{-(j+1)})`, `j ≥ 1`, it is
  `2^{-j} sin²(π 64^{3j-1} t / 2)`; it vanishes outside `[0, 1/2)`. It is continuous with the
  modulus `detModulus` (`sup_j 2^{1-j} min(2, 4 · 64^{3j-1} h)`), so (H.2) holds with
  `detGenModulus = 2 levelModulus + detModulus`.
- On the grid of `64^{3J+2}` steps the left Riemann sums of `detDrive` are exact on the slots
  `j ≤ J + 1` (the samples pair up, `sin² θ + sin²(θ + π/2) = 1`) and vanish on the later slots
  (the samples are zeros of the profile): they stop at `detSum(J + 2)` (`sum_detDrive_grid`). The
  integral over `[0, 1/2]` is at least every `detSum(j)` (`detSum_le_detPrim`).
- (H.1): the hidden row does not enter (H.1)(1); `L = 3`; at the origin `b` is deterministic and
  `σ` vanishes because every threshold is `≤ 0` (`gatedGrowth_assumptionH1`). The coefficients are
  jointly measurable and not adapted (`not_detGen_isAdapted`, at `t = 33/64`, `x₂ = -3`).

**The two solutions.** The solution of (1.1) is deterministic, `X_t = (0, -1 + ∫_0^t detDrive)`,
`Y = Z = 0`: for `t ≥ 1/2` its second component is above every threshold, the gate is closed, and
before `1/2` the field vanishes (`detGen_solves`). On `π_N`, `N = 64^{3J+2}`, the scheme has the
solution `((0, x_i), 0, 0, 0)` with `x_{i+1} = x_i + detDrive(t_i) τ - e_i |ΔB_i| γ(θ_K - x_i)`
(`detTuple_isSolution`): up to the window of level `K = 3J + 2` it rests at `-1 + detSum(J + 2)`,
which is at or above the thresholds of the levels `k < K` (so the diffusion term vanishes where
the field reads beyond the current step) and below `θ_K` by `4^{-(J+2)}/4`; in the window the field
reads the increment of the current step (`levelSign_mul_increment`), so the recursion is adapted,
and `x` moves down by at least `4^{-(J+2)}/4 · ∑ 2^{-K} |ΔB_l|` over the odd steps of the window.

**The bound.** `𝔼|X_1 - X^π_N|² ≥ (2^{3J+1}/2 · 4^{-(J+2)}/4 · 𝔼|G|)² = (2^J 𝔼|G| / 64)²`, by
`lintegral_window` and `(𝔼 F)² ≤ 𝔼 F²`; the right side is at most `C (12² + 1)`
(`detGenModulus ≤ 12`, `R_π ≤ 1`). The constant clause fixes `T = 1`, `α = 0`, `β₁ = 1`, `β₂ = 0`,
`L = 3` and the spectral norms of `G` first; the same instance defeats every `C`.

**What it does not show.** It refutes the printed text read literally: (H.1) never states that
the coefficients are adapted. With adapted coefficients Proposition 4.1 is proved
(`time_error_adapted`). The violation is slow (`2^J / 64` on a grid of `64^{3J+2}` steps); it
says nothing about a computation with an adapted generator.

**Checked by other means.** `audit/verify/detector_mc.py` re-implements the field, the drift and
the scheme from their definitions and finds, on `N = 64²`: the Riemann sums equal to `detSum(2)`,
the integral `1/12`, no step whose diffusion term reads beyond the current step, and the mean of
`x̄(1) - x_N` above the bound of the Lean proof.

## Lemma A.3, `a_prior_time_error`: refuted

`a_prior_time_error_admissible` (`MVFBSDEContinuous/Acceptance/LemmaA3Printed.lean`); the
setting is `lemmaA3_printed_setting`. Written 14 November 2026.

**What is different from Proposition 4.1.** The left side of the lemma only sees `G δX`,
`G^* δY`, `G^* δZ`, so a component hidden from (H.1)(1) does not enter it; the anticipating
term must sit in a visible component, and the scheme is then coupled. But the constant of the
lemma comes before the space, the generator, the modulus and `N` (the statement holds for every
`N ≥ 1`), so the generator may be made for one grid: no coarser level has to be switched off.

**The generator** of level `K ≥ 1` (`a3Gen S K = driftClip (S.levelPart K) (gridDrive K)`,
`n = m = d = 1`, `G = I_1`, `T = 1`, `N = 64^K`, initial value `-1`): `b = gridDrive K (t)`,
`σ = -z + c(ω, t) κ(x)`, `f = g = x`, with `c` the field of level `K` alone (zero outside the
window `[ℓ_K, ℓ_{K+1})`) and `κ` the clip to `[-1, 1]`. It is `clipGrowth` (the generator of
the refutation of Remark 4.3's loss bound) with a deterministic drift: (H.1) holds with `α = 1`,
`β₁ = 0`, `β₂ = 3/4`, `L = 2`; at the origin `b` is deterministic and `σ = 0`. (H.2) holds with
`a3Modulus K = levelModulus + min(4, 4π 64^{K+1} h)`. `gridDrive K` is
`4 sin²(π 64^{K+1} t / 2)` on `[0, 1/2]` and `0` elsewhere: it vanishes at every grid time of
`π_N` and its integral over `[0, 1/2]` is `1`.

**The two solutions.** The solution of (1.1) is deterministic: `X_t = -1 + ∫_0^t gridDrive K`,
which is `0` from `1/2` on, so `κ(X) = 0` where the field lives; `Y_t = ∫_t^1 X`, `Z = 0`
(`a3Gen_solves`). On `π_N` the drift is never seen, `X^π` stays at `-1` until the window and
`κ(X^π) = -1` throughout, so the diffusion term does not depend on the state:
`X^π_i = -1 - S_i`, `S_i = ∑_{l<i} e_l |ΔB_l|`. Then the decoupling field is affine:
`Y^π_i = A_i X^π_i + B_i` with `A_i = 1 + (N - i) τ`, `B_i = -∑_{l ≥ i} A_{l+1} e_l 𝔼|ΔB_l|`,
`Z^π = 0`, and `M^π_i = -∑_{l<i} A_{l+1} e_l (|ΔB_l| - 𝔼|ΔB_l|)`
(`a3Tuple_isSolution`). `M^π` is a martingale because `|ΔB_l|` is independent of `𝔽_{t_l}`
(`a3Mc_condExp`), and strongly orthogonal to the Brownian grid because
`𝔼[(|ΔB_l| - m) ΔB_l] = 0` by the symmetry of the Gaussian law (`a3P_condExp`).

**The bound.** The left side is at least `α 𝔼|X_1 - X^π_N|² = 𝔼(1 + S_N)² ≥ (2^{K-2} 𝔼|G|)²`.
On the right, every squared difference is bounded pointwise by a multiple of `(1 + S_N)²` plus a
multiple of `(𝔼 S_N)²`, `𝔼(1 + S_N)² ≤ 2 + 2 · 4^{K-1}` (weighted Cauchy–Schwarz) and
`𝔼 S_N ≤ 2^{K-1}`; with `ε₁ = g²/704`, `ε₂ = g²/32`, `g = 𝔼|G|`, the `ε` terms are at most
`g² 4^{K-1}/8` plus a constant, the term `C(ω̄(τ)² + R_π)` at most `66 C`, and the term with
`τ^{1/2} = 8^{-K}` at most `54 C + g² 4^{K-1}/16` for `K` large (`a3_bound_fails`,
`exists_a3_level`). So the inequality fails for large `K`.

**What it does not show.** As for Proposition 4.1: the printed text read literally, in which
(H.1) never states that the coefficients are adapted. With adapted coefficients the lemma is
proved (`a_prior_time_error_adapted`). The generator depends on the grid, which the order of
the lemma's quantifiers allows; a reading that fixes the generator before `C` is a different
statement and is not refuted here. Non-adaptedness of the coefficients is proved for the level
`K = 1` only (`not_a3Gen_isAdapted`); for the other levels it follows from the proved adapted
clause, since the inequality fails.

**Checked by other means.** `audit/verify/lemmaA3_mc.py` re-implements the generator and the
tuple from their definitions and finds, on `N = 64²` and `N = 64³`: the residuals of the forward
and backward equations of (2.1) at rounding level, sample means of `ΔM` and `ΔM ΔW` at zero,
and the left side growing with `K` while the `ε` and `τ^{1/2}` terms stay small.
