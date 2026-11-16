## Lemma A.3 (`MVFBSDE.PaperSpec.a_prior_time_error` and its adapted companion): the author's account

Written by the statement author, for reviewers to read after their verdict. It is not a review.

**What the paper prints** (arXiv v3, Lemma A.3, lines 5429–5489; the same number in the journal
version). Under (H.1) and (H.2), with the constants `α, β₁, β₂, G` of (H.1)(1) and `L` of
(H.1)(2), for `N ∈ ℕ`, the solution `(X, Y, Z)` of (1.1), the step averages
`Z̄_i = τ_N^{-1} 𝔼_i ∫_{t_i}^{t_{i+1}} Z_s ds`, a solution `(X^π, Y^π, Z^π, M^π) ∈ 𝒮_N` of (2.1),
and `δX = X − X^π`, `δY = Y − Y^π`, `δZ = Z̄ − Z^π` on the grid, the lemma asserts for all
`ε₁, ε₂ > 0` one inequality: `α 𝔼|GδX_N|² + ∑_{i<N} 𝔼[β₂|GδX_i|² + β₁(|G^*δY_i|² + |G^*δZ_i|²)]τ_N`
is at most `∑_{i<N} 𝔼[ε₁(|δY_i|² + |δZ_i|²) + ε₂|δX_i|²]τ_N + C(ω̄(τ_N)² + R_π(X, Y, Z))
+ C τ_N^{1/2}(∑_{i<N} 𝔼[|δX_i|² + |δY_i|² + |δZ_i|²]τ_N + 𝔼|M^π_N|²)`, "where `C` is a constant
depending only on `ε₁, ε₂` and the constants in (H.1)".

**The two clauses.**

| clause | proposition | content |
|---|---|---|
| as printed | `a_prior_time_error` | `∀ n m T G α β₁ β₂ L ε₁ ε₂, ∃ C > 0`, then `d`, the space, the setting, `ξ₀`, the generator with (H.1), `ω̄` with (H.2), `N ≥ 1`, the solution of (1.1), the solution of (2.1) |
| with adapted coefficients | `a_prior_time_error_adapted` | the same, with `gen.IsAdapted S.filtration T` |

The conclusion of each is `AprioriTimeErrorBound` (same module), the display written out term
by term.

**Representation choices and readings.**

- *Where `C` is quantified.* As for Lemma A.2 (its account, first item): the sentence that
  introduces `C` gives its dependence, so the lemma is read as uniform: `C` is chosen after the
  constants of (H.1) and the `ε`s, before everything else, `N` and both solutions included. The
  printed order "`N`, the solutions, then for all `ε`" is kept among the quantifiers that follow
  `C`; with `∃ C` after the solutions the statement would be nearly vacuous (every term is
  finite on `𝒮_N`).
- *`T` before `C`.* The constants of (H.1) are given on `[0, T]`, and the printed proof uses
  `τ_N ≤ T` and `max{T, 1}` while calling its constants dependent "only on the constants in
  (H.1)" (READINGS row 64 reads Section 4's constants the same way). Letting `C` depend on `T`
  is my reading; it is the weaker of the two. Whether a `T`-free `C` exists is not settled.
- *The dimensions.* `n, m` come with `G`; `d`, the space and the generator come after `C`, so
  `C` is dimension-free in `d`, which is what "only on" says.
- *"The solution".* Every triple with `SolvesMVFBSDE` (READINGS row 51), as in Section 4.
- *The grid values.* `δX_i = X_{t_i} − X^π_i` with `t_i = gridTime T N i`; `δX_N` uses `t_N`,
  which equals `T`. `Z̄_i` is `zBar` (READINGS row 54). The càdlàg extension of `Z̄` plays no
  role in the inequality.
- *`[0, ∞]`.* Every term is an expectation of a nonnegative quantity; coefficients enter by
  `ENNReal.ofReal`, all nonnegative under (H.1)(1). `R_π` is in `[0, ∞]` (READINGS row 60): if it
  is infinite the bound holds trivially, as in the paper.
- *Adaptedness.* (H.1) does not state it (`audit/FINDINGS.md`, item 1). The printed proof uses it
  (line 5683: `δb(t_i) ∈ L²(𝓕_{t_i})`; the orthogonality of `ΔM^π_i` to `σ(t_i, ·)ΔW_i`). The
  clause as printed is refuted (`a_prior_time_error_admissible`,
  `MVFBSDEContinuous/Acceptance/LemmaA3Printed.lean`; account in `PrintedSection4.md`), with two
  qualifications of scope: the generator is not adapted and is made for the challenged grid,
  which the order of the lemma's quantifiers allows; and the scheme solution has a nonzero grid
  martingale `M`. On the Brownian filtration a square-integrable martingale in continuous time
  that is strongly orthogonal to `W` is constant, so this refutation does not cover the reading
  of `𝒮_N` with a martingale on `[0, T]`. That reading has its own clause,
  `a_prior_time_error_literal` (`PaperSpec/AppendixA3Literal.lean`: the scheme solution is the
  grid tuple of a `LiteralInSN` member for the Brownian motion, nothing else changed), refuted
  in `Acceptance/LemmaA3Literal.lean` with a scheme solution whose `M` is `0`: the per-grid
  generator `meanClipGen S K` has `b = −y`, `σ = −z + c·κ(𝔼_μ[y])`, `f = 0`, `g = 𝔼_ν[x]`, so
  the backward equation has deterministic data and the anticipating part of `X` is never
  absorbed by `M`; the zero triple solves (1.1), and on `π_{64^K}` the scheme has the solution
  `X_i = −y* t_i − S_i`, `Y = y* = −𝔼S_N/2`, `Z = 0`. The generator is jointly measurable and
  not adapted (`lemmaA3_literal_setting`). Correction: `a_prior_time_error_literal_adapted`.
  Not reviewed.

**The witness.** `a_prior_time_error_adapted_hypotheses` (and `a_prior_time_error_hypotheses`)
is the instance of Proposition 4.1's witnesses: a complete space, a Brownian setting in dimension
one, `T = 1`, (H.1) with `G = 1, α = 0, β₁ = 1, β₂ = 0, L = 1`, adapted coefficients, (H.2), a
solution of (1.1) with `𝔼|Y_t|² = t`, and a solution of (2.1) for every `N ≥ 1`. The hypotheses
of the lemma are exactly these.

**Settled: the lemma is true with adapted coefficients, by another route.**
`MVFBSDE.Acceptance.a_prior_time_error_adapted`. Route (mine): with
`û = (X_{t_i}, Y_{t_i}, Z̄_i, 0) ∈ 𝒮_N` and its auxiliary processes `ū` of Section 3, Lemma A.2
(proved with adapted coefficients) compares the solution `u` of (2.1) with `ū`; `ū` solves
(2.3) at `λ₀ = 1` with the zero generator and adapted sources, so no stochastic integral against
`ΔM^π` is ever formed. The left side for `û − u` is at most twice that for `u − ū` plus
multiples of `𝔼|û − ū|²`, which are bounded by the estimator of `û`, itself at most
`K(ω̄(τ_N)² + R_π)` (the bound used for Proposition 4.1). The term `ε₂𝔼|G(X_N − X̄_N)|²` of
Lemma A.2 is absorbed by `min{1, α}𝔼|G(X_N − X̄_N)|²` when `α > 0`; when `α = 0` it is bounded by
the forward estimate of Proposition 2.1 for `τ_N ≤ 1`, and for `τ_N > 1` the left side is at most
`(β₁ + β₂)(‖G‖² + ‖G^*‖² + 1) τ_N^{1/2} ∑ 𝔼|δΘ_i|²τ_N`. The term `𝔼|M^π_N|²` of the right side is
not needed. The constant is `LemmaA3.discConst` combined with `timeErrorConst T L 1`.

**The printed proof, classified** (line numbers of arXiv v3).

- Display (A.20)/(A.21), lines 5523–5579: the expansion of `𝔼⟨GΔδX_i, ΔδY_i⟩` drops the product
  `−𝔼⟨∫G(σ(t) − σ^π(t_i))dW, ΔM^π_i⟩`. Its part with `σ^π(t_i)` vanishes by Definition 2.1 (given
  adaptedness); its part with `σ(t) − σ̄(t_i)` need not (`audit/FINDINGS.md`, item 6). Young's
  inequality bounds it only by `ε𝔼|M^π_N|²` plus `ε^{-1}` times the regularity terms, which the
  right side does not have with weight `τ_N^{1/2}`. **Gap**; the conclusion survives (above).
- Line 5714 (`Σ_{i,2}`): `𝔼|∫(Z − Z^π_i)dW − ΔM^π_i|²` written as the sum of the two squares.
  **False as an equality** (FINDINGS item 6 gives the example), harmless as an upper bound with a
  factor 2 (routine).
- Lines 5635 and 5721 (`𝔼∫⟨Z_t − Z̄_i, ·⟩dt = 0` against `𝓕_{t_i}`-measurable factors):
  correct; routine justification omitted (conditional mean of `Z̄_i`), and it uses adaptedness
  of `δσ(t_i)`.
- Line 5683 (`δb(t_i) ∈ L²(𝓕_{t_i})`): uses adaptedness of the coefficients, which (H.1)
  does not state; integrability justified explicitly in the Lean (`coef_diff`, `coef_sm`).
- The final combination (lines 5836–5845): the bound `∑𝔼∫|Θ_t − Θ̄_i|² ≤ max{T, 1} R_π` is
  correct (routine); it shows the `T`-dependence of the printed constant.
- Line 5926 belongs to the proof of Proposition 4.1, not to this lemma (FINDINGS item 6).
