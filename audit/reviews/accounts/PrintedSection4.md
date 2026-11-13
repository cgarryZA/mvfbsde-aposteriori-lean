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

## Open: Proposition 4.1 and Lemma A.3

`time_error`, `time_error_constant_dependence`, `a_prior_time_error`.

These quantify over the solutions of (2.1) only, which must be adapted. The instances above do not
refute them, and by the author's (unformalised) reasoning they cannot: for `hiddenGrowth` the
visible rows form an adapted monotone system with zero data, which forces `Y = Z = M = 0`, and the
hidden row then stays at `0`; for `clipGrowth` a kick needs `Z ≠ 0`, and the scalar fixed-point
equation for `Z_0` that a kicked solution would have to satisfy seems to have only the root `0`. A
counterexample needs a nonzero adapted solution of (2.1) that differs from the grid values of the
continuous solution. With one coefficient fixed before `N` and obeying (H.2), the field is
non-adapted at grid times of `π_{N_K}` before the window of level `K` (the coarse levels), where an
adapted solution forces the state it multiplies to vanish; a kick at the start of the window would
have to come from a coefficient that vanishes on the continuous solution, and the Riemann-sum errors
of a time-regular drift give one only of size `O(τ_N)` and from time `0` on. No construction was
found, and no proof: the printed proofs use adaptedness (FINDINGS item 6 for Lemma A.3). For Lemma
A.3, whose constant comes before the generator and `N` (so a per-grid field is allowed and the junk
disappears), the left side only sees `G δX`, `G^* δY`, `G^* δZ`, so the hidden-component
construction does not apply, and a visible anticipating term needs an exact coupled discrete
solution of (2.1) with Brownian increments, which was not found. Status: neither proved nor refuted.
