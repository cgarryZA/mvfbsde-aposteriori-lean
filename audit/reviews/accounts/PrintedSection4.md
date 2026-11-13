# Account: the printed clauses of Lemma A.2, Section 4 and Lemma A.3 without adaptedness

The statement author's account of the refutations (and the open cases) of the printed clauses
that omit adaptedness of the coefficients in Lemma A.2, Proposition 4.1, Theorem 4.2,
Corollary 4.3, Remark 4.3 and Lemma A.3 (issue #15, issue #11). The propositions themselves are
unchanged; each refutation is a theorem whose type is `¬ PaperSpec.<name>`. No review marker.

## Lemma A.2, `lemma_stab_a_priori_exp_uniform`: refuted

`MVFBSDE.Acceptance.lemma_stab_a_priori_exp_uniform_admissible`
(`MVFBSDEContinuous/Acceptance/LemmaA2Printed.lean`).

**What the clause says.** For `G, β₁, β₂, L` there is `C` such that for every space, filtration,
`T`, pair of generators (the first with (H.1) for these constants), grid, `λ₀`, sources, initial
values, driving martingale, pair of solutions of (2.3) and every `ε₁, ε₂, ε₃ > 0` the estimate
holds with `C`. The constant comes before the grid and the `ε`'s.

**The instance.** The completed Wiener space with the augmented Brownian filtration
(`exists_complete_setting`), `T = 1`, `d = 1`, both generators `futureCoupling S`
(`b = -y`, `σ = -z + c(ω, t) y`, `f = x`, `g = x`, `c` a weighted sign of the increment of the
current step of every prime grid), which satisfies (H.1) with `G = I_1`, `α = 1`,
`β₁ = β₂ = 1/2`, `L = 2` and is not adapted (`printed_refutations_setting`); zero sources, the
initial value `0` twice, `λ₀ = 1`, the sign walk on a prime grid `π_p`, `p ≥ 64`, and the two
solutions `designTuple p` and `0` of (2.1), the instance of the refutation of Corollary 2.2.

**The argument.** With one generator, zero sources and one initial value, all the difference
terms (`db, dσ, df, dg`, `ξ₀ - ξ₀'`) vanish. Take `p ≥ 4C + 64`, so `C τ_p ≤ 1/4`, and
`ε₂ = ε₃ = 1/4`, `ε₁ = x_p² / (4 (y_0² + 1))` (chosen after the solutions, as the printed order
allows). Everything is deterministic, and the estimate becomes the real inequality
`x_p² + Q/2 ≤ ε₁ y_0² + x_p²/4 + Q/4 + C τ_p Q ≤ x_p²/2 + Q/2` with
`Q = ∑_i (x_i² + y_i²) τ_p`, which contradicts `x_p > 0` (`designX_last_pos`).

**Paper's class.** Complete space, complete right-continuous filtration, coefficients jointly
measurable with (H.1); Lemma A.2 is a discrete lemma and asks no more of the driver than to be a
driving martingale, which the sign walk is. No Lean junk value is used: all quantities are finite
sums of squares of real numbers.
