# Printed proof steps: Sections 2–4 and the appendix displays

A reading of the 75 `proof-step` claims of `audit/claims.json` whose identifier's second
component is `sec2`, `sec3`, `sec4` or `eq`. Line numbers are those of the arXiv v3 source
(`mft_fbsde_revision.tex`). Restatements and repairs are the reader's own. Each step was read in
the context of its proof. It was checked against `audit/FINDINGS.md`, the proof notes under
`audit/notes/` and the Lean proofs. The reader is an AI model of the author's family. This is a
non-blind, supplemental reading, not a review promoted through `machinechecked review`, and not a
human review. A Lean lemma listed beside a step is the declaration that carries the step (or its
corrected form). It is not evidence that the printed step is right.

## Verdicts

- **holds**: true as printed, with the justification the paper gives or a routine one.
- **holds-with-gap**: true, but the printed justification is missing or wrong (the correct one is
  given).
- **false**: the printed claim fails (counterexample or precise failure given).
- **depends**: true only under an assumption the paper does not state. Every such step here needs
  the same one: the random coefficients are adapted at **every** argument. That is,
  `ω ↦ φ(ω, t_i, θ, μ)` is `𝓕_{t_i}`-measurable. (H.1) states this only at `(0, δ₀)`
  (FINDINGS item 1; `Generator.IsAdapted` in Lean). With this assumption every "depends" step
  below holds.
- **not checked**: none. Every step was checked.

A step that only invokes an earlier printed result (Proposition 2.1, Theorem 3.2, Proposition 4.1)
is judged as an inference. It is marked "holds" when the inference is right. That earlier result
is itself refuted as printed without adaptedness (FINDINGS item 1), and proved with it.

## Summary

| verdict | count |
|---|---|
| holds | 54 |
| holds-with-gap | 3 |
| false | 3 |
| depends (adaptedness of the coefficients) | 15 |
| not checked | 0 |
| total | 75 |

**False steps.**

1. `RSZ:sec2:p24-sources` (1398–1426): the perturbed source `γ^c_i` is printed with `−β₂ G z_i`.
   That term is ill-typed unless `n = m` and `d = 1`. Even then the fixed point does not solve
   (2.3) at `λ₀ + c`. With `−β₂ G x_i` the fixed point does solve it (FINDINGS item 7).
2. `RSZ:sec4:thm42-step-summarize` (2996–2997): the terminal values `X̂_N`, `Ŷ_N` never enter
   `ERR`, so the estimator is not bounded by `ERR`. Take `b = −y`, `σ = −z`, `f = x`, `g = x`,
   `ξ₀ = 0` (exact solution 0), and the approximation that is 0 except `X̂_N = Ŷ_N = a`. Then
   `ERR = R_π = 0` and the estimator is `2a²` (FINDINGS item 3).
3. `RSZ:eq:DeltaGXY_N_conts` (A.20, 5529–5557): the expansion drops the product
   `−𝔼⟨∫G(σ(t) − σ^π(t_i)) dW, ΔM^π_i⟩`. Its part with `σ(t) − σ̄(t_i)` is not zero by
   anything in Definition 2.1, which gives orthogonality of `ΔM^π_i` to `c ΔW_i` only. The
   failure of that orthogonality is shown on bare increments: with `ΔM = (ΔW)² − τ` and
   `H = W − W_{t_i}`, `𝔼[ΔM ∫H dW] = τ²`. No closed instance of (1.1) together with its scheme
   was built in which the dropped term is nonzero. So "false" here means the identity is not
   valid at the generality claimed (FINDINGS item 6).

**Steps that depend on adapted coefficients.** These are `sec3:eff-A-isometry`,
`sec3:eff-A-covariance`, `sec3:rel-recast`, `sec2:p24-welldefined`,
`sec4:thm42-step-residual-identity`, `sec4:thm42-step-A1`, `sec4:cor43-step-membership`,
`eq:exp_Psi`, `eq:deltaX_stab`, `eq:delta-Y_i_estimate`, `eq:difference_fwd`,
`eq:DeltaGXYZ_N_conts`, `eq:Sigma_i2_conts`, `eq:Sigma_i3_conts` and `eq:time_error_X`. Two of
them have a further defect:

- `eq:DeltaGXYZ_N_conts` (A.22): its first line is (A.20), so the inequality is established only
  with (A.20)'s omitted term added to the right side.
- `eq:Sigma_i2_conts` (A.24): an equality in its derivation is false (see the table). The bound
  itself holds after a change of constant.

**Holds with a gap.** These are `sec2:p24-norm`, `sec2:p24-stab` and `eq:time_error_YZ`.

## Proof of Corollary 2.2 (lines 1283–1288)

| claim id | location | verdict | reason | Lean |
|---|---|---|---|---|
| `RSZ:sec2:cor22-step1` | 1283–1288 | holds | With the same generator and the same sources and initial value, every term on the right of Proposition 2.1 is zero: each is `λ₀(φ − φ) + s − s`. | `aeEq_of_sourceStable` (`hg`, `h0`) |
| `RSZ:sec2:cor22-step2` | 1283–1288 | holds | A zero left side gives a.s. equality of `X_i`, `Y_i` (all `i`), `Z_i` (`i < N`) and `M_N`. Then `M_i = 𝔼_i[M_N]` gives `M_i` at every grid index. That last step is routine and omitted. The reading in which `Z` has no terminal value (FINDINGS item 10) is needed. | `aeEq_of_sourceStable`, `ae_eq_of_isGridMartingale_last`, `ae_eq_of_tripleErrorSq_eq_zero` |

## Proof of Proposition 2.4 (lines 1381–1474)

| claim id | location | verdict | reason | Lean |
|---|---|---|---|---|
| `RSZ:sec2:p24-norm` | 1387–1396 | holds-with-gap | The space is Banach only as a space of a.s. classes. Completeness is asserted, not argued. The martingale condition and the strong-orthogonality condition are closed under `L²` limits, because conditional expectation and `L²×L²→L¹` products are continuous. The norm controls `M_i` only through `M_N`, via `M_i = 𝔼_i[M_N]`. The map ignores `m`, so completeness of the triples suffices. | `tripleErrorSq`, `exists_memL2At_tendsto`, `ae_eq_of_tripleErrorSq_eq_zero` |
| `RSZ:sec2:p24-sources` | 1398–1426 | false | `γ^c_i` is printed with `z_i` where `x_i` is needed (see the summary). With `x_i` the algebra checks out. For the drift, `(1−λ₀)β₁(−G^*Y) + λ₀b + c(β₁G^*Y + b) = (1−λ₀−c)β₁(−G^*Y) + (λ₀+c)b`. The diffusion, the driver and the terminal term work the same way. | `contSources`, `solvesLambda_contSources_iff` |
| `RSZ:sec2:p24-welldefined` | 1427–1430 | depends | The sources must lie in `𝓜²`. Square integrability follows from (H.1)(2)–(3) and `𝒲₂(ℙ_θ, δ₀)² = 𝔼\|θ\|²`. Their `𝓕_{t_i}`-measurability needs adapted coefficients. Without it the map can be undefined: a drift reading a future increment leaves (2.3) without a solution at `λ > 0`. | `contSources_admissible`; refutation `futureDrift_no_solvesLambda`, `moc_bwd_imp_admissible` |
| `RSZ:sec2:p24-stab` | 1436–1463 | holds-with-gap | The instance is correct: same generator and the same `ξ₀`, so only the source differences remain. But "`C` depending only on the constants of (H.1)" is not part of Proposition 2.1 as printed, which fixes `C` after the generator (FINDINGS item 13). It comes from Proposition 2.1's proof, and matters only for the claim about what `c₀` depends on. | `SourceStable`, `sourceStable_of_stab_exp_adapted`, `UniformSourceStability` |
| `RSZ:sec2:p24-lip` | 1465–1466 | holds | Routine. The source differences are `c` times Lipschitz differences, plus `β₁G^*`, `β₂Gx` and `Gx_N` terms. With `𝒲₂ ≤ L²` and `Nτ = T` they are at most `c²K` times the input distance. The letter `C` is reused for `C·K`. | `sourceGap_contSources_le`, `contConstant` |
| `RSZ:sec2:p24-contraction` | 1469–1473 | holds | `c²C ≤ 1/2` for `c ≤ 1/√(2C)`. `c₀ < 1` needs `C > 1/2`, which is routine after enlarging `C`. | `contLength`, `mul_sq_contLength_le` |
| `RSZ:sec2:p24-fixedpoint` | 1469–1473 | holds | This needs the corrected `γ^c`. Uniqueness is left implicit but is routine: every solution at `λ₀ + c` is a fixed point of the map, and fixed points are unique. `c = 0` is the hypothesis. | `uniquelySolvable_add` |

## Proof of Theorem 2.5 (lines 1477–1479)

| claim id | location | verdict | reason | Lean |
|---|---|---|---|---|
| `RSZ:sec2:t25-step1` | 1477–1479 | holds | At `λ = 0`, Lemma 2.3 gives existence for all sources and Corollary 2.2 gives uniqueness. | `uniquelySolvable_of_assumptionH1` (`hbase`) |
| `RSZ:sec2:t25-step2` | 1477–1479 | holds | `c₀` does not depend on `λ₀`, and the `N₀` and `C` of Proposition 2.1 are uniform in `λ₀ ∈ [0, 1]`. So `⌈1/c₀⌉` continuation steps reach `λ = 1`. | `uniquelySolvable_of_assumptionH1` (`hk`) |
| `RSZ:sec2:t25-step3` | 1477–1479 | holds | At `λ = 1` with zero sources, (2.3) is (2.1) term by term. | `solvesLambda_one_zero_iff`, `lambda_one_implies` |

## Proof of Theorem 3.1 (lines 1712–2025)

| claim id | location | verdict | reason | Lean |
|---|---|---|---|---|
| `RSZ:eq:error_delta_bwd_imp` | 1712–1754 | holds | Subtract the summed scheme from the residuals. `δM_0 = 0` because `M̂_0 = M_0 = 0`. Typo: the `𝔼` before the last bracket is missing (line 1741). | `estimator_le_errorSq` (`h1`–`h4`, `hae`) |
| `RSZ:sec3:eff-terminal-term` | 1755–1766 | holds | `(a+b)² ≤ 2a² + 2b²`, the Lipschitz bound of `g`, and `𝒲₂(ℙ_{X̂_N}, ℙ_{X_N})² ≤ 𝔼\|δX_N\|²`. | `meanSq_sub_le_of_isLipschitzW2` (in `h2`) |
| `RSZ:eq:efficient_error1_bwd_imp` | 1767–1781 | holds | This collects the four terms. `𝔼\|δX_0\|²`, `𝔼\|δX_N\|²` and `𝔼\|δY_N\|²` are at most the maxima over `𝒩`. | `estimator_le_errorSq` |
| `RSZ:sec3:eff-A-split` | 1783–1804 | holds | `\|a+b+c+d\|² ≤ 4Σ\|·\|²` (the first line of the display). | `estimator_le_errorSq` (`h3`) |
| `RSZ:sec3:eff-A-isometry` | 1805–1816 | depends | `𝔼\|Σ_j δσ_j ΔW_j\|² = Σ_j 𝔼\|δσ_j ΔW_j\|²` needs `δσ_k` to be `𝓕_{t_k}`-measurable for the cross terms to vanish. The paper invokes adaptedness here, but (H.1) does not state it. It fails without it: with `σ = L x sgn(ΔW_i)` on step `i`, every cross term equals `L²τ x²`. The drift part (Cauchy–Schwarz, `Στ = T`) holds. | `lintegral_norm_sum_mulVec_increment_sq` (`hmart`); refutation `error_efficient_discrete_exp_admissible` |
| `RSZ:sec3:eff-A-covariance` | 1817–1827 | depends | `𝔼\|HΔW_j\|² = τ𝔼\|H\|²` uses `𝔼_j[ΔW_jΔW_j^*] = τI` with `H` `𝓕_{t_j}`-measurable, so it needs adapted coefficients. With `H` non-adapted and `d ≥ 2` it can fail. | `lintegral_norm_sum_mulVec_increment_sq` |
| `RSZ:sec3:eff-lipschitz-diff` | 1828–1837 | holds | (H.1)(2) and the coupling bound `𝒲₂² ≤ 𝔼\|·\|²`. | `meanSq_sub_le_of_isLipschitzW2` (`hLip`) |
| `RSZ:eq:efficient_error2_bwd_imp` | 1838–1859 | holds | `Σ_j 𝔼\|δX_j\|²τ ≤ T max_i 𝔼\|δX_i\|²`, and likewise for `δY`. | `estimator_le_errorSq` (`hdrift`, `hSD`) |
| `RSZ:sec3:eff-B-split` | 1863–1885 | holds | `\|a+b+c+d\|² ≤ 4Σ\|·\|²`. | `estimator_le_errorSq` (`h4`) |
| `RSZ:sec3:eff-B-orthogonality` | 1886–1900 | holds | `𝔼⟨δZ_jΔW_j, Δ(δM)_k⟩ = 0`. For `j ≠ k` this is martingale orthogonality. For `j = k` it uses `𝔼_j[Δ(δM)_j ΔW_j^*] = 0` (strong orthogonality, and `δM` is a difference of two such martingales) with `δZ_j` adapted. Only membership in `𝒮_N` is used, not adapted coefficients. | none (Lean uses a factor 2 instead) |
| `RSZ:sec3:eff-B-isometry` | 1902–1916 | holds | `δZ_j ∈ L²(𝓕_{t_j})`. The `ΔW` sum is an isometry, and the martingale increments are orthogonal. | `lintegral_norm_sum_mulVec_increment_sq` |
| `RSZ:sec3:eff-B-telescope` | 1932–1955 | holds | `Σ_{j≤i}𝔼\|Δ(δM)_j\|² = 𝔼\|δM_{i+1}\|² ≤ 𝔼\|δM_N\|²`. The monotonicity in `i` is left implicit and is routine. | `IsGridMartingale.meanSq_le_last` |
| `RSZ:sec3:eff-f-sum` | 1956–2009 | holds | Cauchy–Schwarz with `Στ = T`, (H.1)(2), and the coupling bound. | `estimator_le_errorSq` (`hdrift`) |
| `RSZ:eq:efficient_error3_bwd_imp` | 2010–2022 | holds | Collects the bounds above. | `estimator_le_errorSq` (`h4`) |
| `RSZ:sec3:eff-conclusion` | 2023–2025 | holds | Every constant depends only on `T` and `L`. | `estimator_le_errorSq`, `efficiencyConstant` |

## Proof of Theorem 3.2 (lines 2154–2350)

| claim id | location | verdict | reason | Lean |
|---|---|---|---|---|
| `RSZ:sec3:rel-setup` | 2154–2175 | holds | Fixes `N ≥ N₀` of Proposition 2.1 and a solution. "the solution" presupposes Theorem 2.5. Only "a solution" is used. | `stab_exp_adapted` at `λ₀ = 1` |
| `RSZ:sec3:rel-recast` | 2182–2195 | depends | One reading is coherent: the solution is the first system (the generator of (H.1), zero sources) and the auxiliary processes are the second (zero generator, sources at `Θ̂`, `η̄ = Ȳ_N`, initial value `X̂_0`). The printed roles are swapped: the zero generator cannot satisfy (H.1)(1), as the first system's generator must. That is a typo. The auxiliary processes lie in `𝒮_N`, and the sources in `𝓜²`, only if the coefficients are adapted. The membership claim is refuted without it. | `solvesLambda_one`, `auxiliary_solvesLambda`, `auxSources_admissible`, `Reliability.auxiliary_inSN`; refutation `Acceptance.auxiliary_inSN` |
| `RSZ:sec3:rel-stability` | 2196–2238 | holds | With `λ₀ = 1` and the reading above, every term matches term by term: `g(X̄_N) − Ȳ_N`, and `φ(Θ̄_i) − φ(Θ̂_i)` for `φ = b, σ, f`. Typo: a missing `[` (line 2234). | `errorSq_aux_le_of_stab` |
| `RSZ:sec3:rel-lipschitz` | 2239–2272 | holds | `𝔼\|φ(Θ̄_i) − φ(Θ̂_i)\|² ≤ 4L²(𝔼\|X̄_i−X̂_i\|² + 𝔼\|Ȳ_i−Ŷ_i\|²)`, since `Z̄ = Ẑ`, and `Σ_{i<N}(·)τ ≤ T sup`. | `errorSq_le_of_stab` (`hlipΘ`, `hsum`) |
| `RSZ:sec3:rel-terminal-split` | 2270–2290 | holds | The three-term split has no printed factor. A factor 3 is absorbed in `C`. The index shift uses `X̄_0 = X̂_0` and `Ȳ_0 = Ŷ_0`. | `errorSq_le_of_stab` (`hterm`) |
| `RSZ:sec3:rel-to-estimator` | 2289–2295 | holds | Through (`eq:error_law_Theta_bar_bwd_imp`), each piece is an estimator term. `𝔼\|g(X̄_N) − g(X̂_N)\|² ≤ 4L²𝔼\|X̄_N − X̂_N\|²` is at most the forward maximum at `i = N−1`. | `errorSq_le_of_stab` (`hdX`, `hdY`, `hgap`) |
| `RSZ:sec3:rel-triangle` | 2296–2350 | holds | `\|a+b\|² ≤ 2\|a\|² + 2\|b\|²`. `Z̄ = Ẑ` and `M̄ = M̂` remove those terms. `\|X̂_i − X̄_i\|²` is 0 at `i = 0` and an estimator term otherwise. | `errorSq_le_of_stab` (`htri`) |

## Proof of Theorem 4.2 (lines 2772–2998)

| claim id | location | verdict | reason | Lean |
|---|---|---|---|---|
| `RSZ:sec4:thm42-step-triangle` | 2789–2790 | holds | `𝔼\|X_t − X̂_i\|² ≤ 2𝔼\|X_t − X_{t_i}\|² + 2𝔼\|X_{t_i} − X̂_i\|²`, likewise for `Y`, and `𝔼∫\|Z − Ẑ_i\|² ≤ 2𝔼∫\|Z − Z̄_i\|² + 2τ𝔼\|Z̄_i − Ẑ_i\|²`. The measurability of the differences is left implicit. | `errCont_le_two_mul` |
| `RSZ:sec4:thm42-step-reduction` | 2791–2793 | holds | Both implications are valid consequences of the triangle step. But one of the two reduced targets, (4.reliable_T) with `ERR`, is false (see `summarize`). The printed proof therefore reaches the `ERR_π` form of that bound only through a false statement. | `thm42_bounds_adapted` (another route) |
| `RSZ:sec4:thm42-step-split` | 2797–2838 | holds | The quasi-triangle inequality through the discrete solution. That solution exists by Theorem 2.5, for `N` large. Typo: a stray `]` before `τ_N`. | `thm42_bounds_adapted` |
| `RSZ:sec4:thm42-step-combine` | 2839–2847 | holds | Proposition 4.1 bounds the first bracket. Theorem 3.2 applied to `(X̂, Ŷ, Ẑ, 0) ∈ 𝒮_N` bounds the second, which drops `𝔼\|M^π_N\|²`. One threshold serves both. | `thm42_bounds_adapted`, `a_posterior_conts_errGrid_adapted` |
| `RSZ:sec4:thm42-step-residual-identity` | 2849–2896 | depends | Algebraically right, from (1.1) split over the cells. But it writes `σ̂(t_j)ΔW_j` as the Itô integral `∫σ̂(t_j) dW`, which is defined only if `σ̂(t_j)` is `𝓕_{t_j}`-measurable, that is, with adapted coefficients. If `σ̂(t_j)ΔW_j` is kept outside the integral, the identity holds unconditionally. Typo: a missing `𝔼` (line 2881). | none (Lean does not take this route) |
| `RSZ:sec4:thm42-step-lipschitz-g` | 2897–2937 | holds | The Lipschitz bound of `g`, `𝒲₂² ≤ 𝔼\|·\|²`, and `\|a+b+c\|² ≤ 3Σ\|·\|²`. The maxima run over `{0, …, N}`. | none (another route) |
| `RSZ:sec4:thm42-step-A1` | 2938–2949 | depends | The Itô isometry for `Σ_j∫(σ̂(t_j) − σ(t)) dW` needs an adapted integrand, so `σ̂(t_j)` must be `𝓕_{t_j}`-measurable. The joint measurability of the time integrand is left implicit. The `dt` part (Cauchy–Schwarz, `τ ≤ T`) holds. | none (another route) |
| `RSZ:sec4:thm42-step-A2` | 2951–2958 | holds | (H.2) with `ω̄` increasing gives `ω̄(t − t_j) ≤ ω̄(τ)`. Then (H.1)(2) and the coupling bound. The sum extends from `j ≤ i` to `j < N` by nonnegativity. | none |
| `RSZ:sec4:thm42-step-A3` | 2960–2965 | holds | `𝔼\|Θ_t − Θ̂_j\|²` on the closed cell is at most the `ERR` terms. So the sum is at most `max(T, 1)·ERR`, and `R_π` is not even needed. | none |
| `RSZ:sec4:thm42-step-B1` | 2967–2977 | holds | Here the Itô integrand `Ẑ_j − Z_t` is adapted without any assumption on the coefficients, since `Ẑ_j ∈ L²(𝓕_{t_j})`. | none |
| `RSZ:sec4:thm42-step-B2` | 2979–2987 | holds | As for A2. `\|Ẑ_j − Z_t\|² ≤ \|Θ̂_j − Θ_t\|²`. | none |
| `RSZ:sec4:thm42-step-B3` | 2989–2995 | holds | As for A3. | none |
| `RSZ:sec4:thm42-step-summarize` | 2996–2997 | false | It needs `max_{i∈𝒩}(𝔼\|δX_i\|² + 𝔼\|δY_i\|²) ≤ C(ω̄² + R_π + ERR)`, but `ERR` never sees `X̂_N`, `Ŷ_N` (counterexample in the summary). With `ERR_π`, whose first term is that maximum, the step holds. | refutation `reliable_T_counterexample`, `reliable_T`; corrected `reliable_T_errGrid_adapted` |

## Proof of Corollary 4.3 (lines 3131–3141)

| claim id | location | verdict | reason | Lean |
|---|---|---|---|---|
| `RSZ:sec4:cor43-step-membership` | 3131–3141 | depends | Linear growth, (H.1)(2)–(3) and `𝔼_i[ΔWΔW^*] = τI` give square integrability. `𝓕_{t_i}`-measurability of `b(t_i, Θ̂_i, ℙ_{Θ̂_i})` and the other coefficients needs adapted coefficients. The step also uses the measurability of the trial functions, which is stated where the families are introduced (lines 3062–3070), not cited here. | `deepTuple_inSN0` |
| `RSZ:sec4:cor43-step-estimator` | 3134–3141 | holds | `X̂_0 = ξ₀`, and the forward and backward residuals vanish identically by construction. Only the terminal term is left. This holds for every generator. | `estimator_deepTuple` |
| `RSZ:sec4:cor43-step-apply` | 3134–3141 | holds | (4.efficient_T) has a constant and threshold uniform over `𝒮_N^0`, so they serve every trial. | `efficient_T_adapted`, `deep_bsde_adapted` |

## Lemma A.2 (lines 4326–4541)

| claim id | location | verdict | reason | Lean |
|---|---|---|---|---|
| `RSZ:eq:delta_X_lambda` | 4326–4338 | holds | Subtract the two `λ₀`-systems. The initial and terminal relations follow likewise. | `stabAprioriEstimate_of_adapted` (`hfwd`) |
| `RSZ:eq:delta_Y_lambda` | 4339–4344 | holds | As above, for the backward equation. | `stabAprioriEstimate_of_adapted` (`hbwd`) |
| `RSZ:eq:exp_Psi` | 4515–4531 | depends | The drift and driver terms are algebra: `b̂^{λ₀} − b̄^{λ₀} = λ₀(b̂ − b̄)`, since the `(1−λ₀)` parts at `Θ̄` cancel. The diffusion term uses `𝔼_i⟨GHΔW_i, δZ_iΔW_i⟩ = τ𝔼⟨H, G^*δZ_i⟩`. That needs `H = σ̂^{λ₀} − σ̄^{λ₀} + δψ` to be `𝓕_{t_i}`-measurable, so both generators must be adapted. | `integral_inner_step`, `integral_inner_G_step` |
| `RSZ:eq:exp_Sigma` | 4532–4541 | holds | `Σ_i` contains no `ΔW_i`. Substituting `b̂^{λ₀} − b̄^{λ₀} = λ₀(b̂ − b̄)` gives the display. | `integral_inner_step` |

## Proof of Proposition 2.1 (lines 4793–5101)

| claim id | location | verdict | reason | Lean |
|---|---|---|---|---|
| `RSZ:eq:deltaX_stab` | 4793–4817 | depends | Cauchy–Schwarz on the drift sum is fine. The discrete Itô isometry for `Σ_j H_jΔW_j` needs `H_j` to be `𝓕_{t_j}`-measurable, so both generators must be adapted. Then come the Lipschitz bound of `b^{λ₀}`, `σ^{λ₀}` (constant `β₁‖G‖ + L`) and the Grönwall Lemma A.1. Typo: "`t ∈ [0, 1]`" for `[0, T]` in the setup. | `Setting.forward_step`, `Setting.forward_bound` |
| `RSZ:eq:delta-Y_i_estimate` | 4866–4877 | depends | The expansion of `Δ⟨δY, δY⟩_i` is correct. Taking expectations, the paper cites only the orthogonality of `δM` and `W`. But `𝔼⟨2δY_i − F_iτ, δZ_iΔW_i + Δ(δM)_i⟩ = 0`, with `F_i = f^{λ₀} − f̄^{λ₀} + δγ_i`, also needs `F_i` to be `𝓕_{t_i}`-measurable, so the coefficients must be adapted. The summed identity then follows by telescoping. | `Setting.backward_step`, `integral_norm_add_mulVec_add_sq` |
| `RSZ:eq:delta-Y_N_estimate` | 4878–4902 | holds | `g^{λ₀}` is Lipschitz with a constant at most `‖G‖ + L(1 + 𝒲₂)` terms. `g^{λ₀}(X̄_N) − ḡ^{λ₀}(X̄_N) = λ₀(g − ḡ)(X̄_N)`. | `Setting.terminal_bound` |
| `RSZ:eq:deltaYZ_stab` | 4979–5002 | holds | The absorption (`ε` small, then `τ ≤ ε/4`), backward Grönwall by reindexing Lemma A.1, (`delta-Y_N`), and `𝔼\|δM_N\|² = Σ𝔼\|Δ(δM)_j\|²`. Routine. That `K₁` depends only on `T` and `L` uses `β₂‖G‖ ≤ 2L`, which follows from (H.1). | `Setting.backward_bound`, `Setting.martingale_sum`, `beta₂_mul_specNorm_le` |
| `RSZ:eq:deltaX_senario1_withY0` | 5071–5101 | holds | The Lemma A.2 bound in case 1 goes into (`deltaX_stab`). Then `Cε₂‖G‖²(1+T) sup𝔼\|δX\|²` and `CTτ sup𝔼\|δX\|²` are absorbed, which is legitimate since `sup𝔼\|δX_i\|² < ∞`. Typo: a missing `[` in the diffusion term. | `stab_case_one`, `Setting.bound_case_one` |

## Proof of Lemma 2.3 (lines 5224–5401)

| claim id | location | verdict | reason | Lean |
|---|---|---|---|---|
| `RSZ:eq:MV-fbsde_tilde_n>m` | 5224–5252 | holds | Let `Π = G^*(GG^*)^{-1}G`. Then `GX̄ = 0`, `GX = X̃` and `X_0 = Πξ₀ + (I−Π)ξ₀ = ξ₀`. The forward increment is `−β₁G^*Ỹτ + Πφτ − β₁G^*Z̃ΔW + ΠψΔW + (I−Π)(φτ + ψΔW)`, as required. The backward and terminal equations follow from `GX = X̃`. | not needed (no reduction to a square system); `sol_solvesLambda` |
| `RSZ:eq:P_i_n>m` | 5255–5287 | holds | `(I + β₁τP_{i+1}K)` is SPD and commutes with `P_{i+1} + β₂τI`. A product of commuting SPD matrices is SPD (stated without proof, standard), and `P_i` commutes with `K`. | `LinearScheme.rr`, `Pm_castSucc`, `Ainv_spec`, `Riccati.posSemidef_mul_transpose` |
| `RSZ:eq:dp_n>m` | 5290–5302 | holds | `p_i` appears in its own driver, so each step solves `(I + β₁τP_{i+1}K)p_i = 𝔼_i[p_{i+1}] + τ(P_{i+1}φ̃_i + γ_i)`, which is invertible. The one-step orthogonal decomposition gives `q_i` and `Δm_i`, with `τ𝔼\|q_i\|² ≤ 𝔼\|p_{i+1}\|²`. Cited to the literature, routine. | `LinearScheme.pp`, `qq`, `RR`, `meanSq_zPart_le`, `condExp_orthPart` |
| `RSZ:eq:MV-fbsde_tilde_m>n` | 5334–5368 | holds | With `Q = G(G^*G)^{-1}G^*` the algebra checks out. The asserted `G^*Ȳ = G^*Z̄ = G^*M̄ = 0` is left unargued but is routine. `G^*Ȳ` is a grid martingale with terminal value 0, so `G^*Ȳ = 0`. Then `G^*Z̄ΔW + G^*ΔM̄ = 0`, and multiplying by `ΔW^*` and conditioning gives `G^*Z̄ = 0`, hence `G^*M̄ = 0`. | not needed; `sol_solvesLambda` |
| `RSZ:eq:riccati_n<m` | 5372–5383 | holds | The "straightforward induction" needs the further invariant that `P_i` commutes with `K = G^*G`, as in the first case. `P_N = K` starts it. With it the first case's argument applies verbatim. Routine. | `LinearScheme.rr`, `Pm_castSucc` |
| `RSZ:eq:dp_n<m` | 5384–5401 | holds | As for (`dp_n>m`), with `I + β₁τP_{i+1}`. `Z̃_i = (I + β₁P_{i+1})^{-1}(P_{i+1}ψ_i + q_i)` matches the `ΔW` coefficient. | `LinearScheme.pp`, `qq`, `Binv_spec` |

## Lemma A.3 and the proof of Proposition 4.1 (lines 5511–6013)

Lemma A.3 has no Lean statement. Proposition 4.1 is proved in Lean by another route, through
Theorem 3.2 applied to the grid tuple `(X_{t_i}, Y_{t_i}, Z̄_i, 0)` (`time_error_adapted`,
`ItoStep.estimator_gridTuple_le`). None of the steps below is formalised.

| claim id | location | verdict | reason | Lean |
|---|---|---|---|---|
| `RSZ:eq:difference_fwd` | 5511–5522 | depends | `ΔX^π_i = b^π(t_i)τ + σ^π(t_i)ΔW_i` is written as `∫σ^π(t_i) dW`. That Itô integral is defined only if `σ^π(t_i)` is `𝓕_{t_i}`-measurable, so the coefficients must be adapted. With `σ^π(t_i)ΔW_i` kept outside the integral, the identity holds. | none |
| `RSZ:eq:difference_bwd` | 5524–5527 | holds | `Z^π_i ∈ L²(𝓕_{t_i})`, so `∫Z^π_i dW = Z^π_iΔW_i`. `f^π(t_i)` enters only `dt`. | none |
| `RSZ:eq:DeltaGXY_N_conts` | 5529–5557 | false | The expansion of `⟨GΔδX_i, ΔδY_i⟩` drops the product `−𝔼⟨∫G(σ(t) − σ^π(t_i)) dW, ΔM^π_i⟩`. The constant part `σ̄(t_i) − σ^π(t_i)` vanishes by strong orthogonality. The part `σ(t) − σ̄(t_i)` is not shown to vanish, and Definition 2.1 does not give it (see the summary). The vanishing first-order terms also need adapted `σ^π(t_i)`. | none |
| `RSZ:eq:DeltaGXYZ_N_conts` | 5580–5631 | depends | Monotonicity of `g`, and (H.1)(1) applied to `(Θ̄_i, Θ^π_i)`, are correct. The add-and-subtract split is correct. It uses `𝔼∫⟨Z_t − Z̄_i, G^*δσ(t_i)⟩ = 0` (printed without `G^*`), which needs `δσ(t_i)` to be `𝓕_{t_i}`-measurable. Its first line is (A.20), so the inequality is established only with the term dropped there added to the right side. | none |
| `RSZ:eq:Psi_i_conts` | 5638–5676 | holds | Young's inequality, (H.2) with `ω̄(t − t_i) ≤ ω̄(τ)`, (H.1)(2) and `𝒲₂(ℙ_{Θ_t}, ℙ_{Θ̄_i})² ≤ 𝔼\|Θ_t − Θ̄_i\|²`. The text names the coupling of `Θ̄_i` with `Θ^π_i`. The one needed is that of `Θ_t` with `Θ̄_i`. The measurability in `t` is left implicit. | none |
| `RSZ:eq:Sigma_i2_conts` | 5719–5756 | depends | Dropping the `δb(t_i)τ` part needs `δb(t_i) ∈ L²(𝓕_{t_i})`, so the coefficients must be adapted. The equality `𝔼\|∫(Z − Z^π_i) dW − ΔM^π_i\|² = 𝔼∫\|Z − Z^π_i\|² + 𝔼\|ΔM^π_i\|²` is false: it drops `−2𝔼⟨∫(Z − Z^π_i) dW, ΔM^π_i⟩`. With `d = 1`, one step, `Z − Z^π_i = H = ±1` on the two halves and `ΔM = ∫H dW`, the left side is 0 and the right side is `2τ`. As an upper bound, `≤ 2(…)` holds, so (A.24) holds with a doubled constant. The Hölder step and the split at `Z̄_i` are correct. | none |
| `RSZ:eq:Sigma_i3_conts` | 5757–5799 | depends | The `δf(t_i)τ` part is dropped silently. It vanishes because `δf(t_i)` is `𝓕_{t_i}`-measurable, which needs adapted coefficients. The Itô isometry for `∫G(σ(t) − σ^π(t_i)) dW` also needs adapted `σ^π(t_i)`. Young, Hölder, (H.1)(2) and (H.2) are correct. | none |
| `RSZ:eq:Sigma_i1_conts` | 5800–5836 | holds | `\|⟨a, b⟩\| ≤ ½\|a\|² + ½\|b\|²`, Hölder in time, and `τ ≤ T^{1/2}τ^{1/2}`. No stochastic integral is involved. | none |
| `RSZ:eq:time_error_X` | 5879–5916 | depends | Summing (A.18) gives `δX_{i+1}`. Cauchy–Schwarz and the Itô isometry (which needs adapted `σ^π(t_j)`) follow. Splitting at `Θ̄_j` gives `ω̄²`, `𝔼\|Θ_t − Θ̄_j\|²` and `𝔼\|δΘ_j\|²` terms. Then Grönwall, and `Σ_j𝔼∫\|Θ_t − Θ̄_j\|² ≤ max(T, 1)R_π`. | none |
| `RSZ:eq:time_error_YZ` | 5983–6013 | holds-with-gap | The printed derivation passes through the energy identity at line 5926, which drops the cross term `𝔼⟨∫(Z − Z^π_j) dW, ΔM^π_j⟩` and a factor 2. It also uses the false splitting at line 5972. A correct justification: with `ΔM̃_j = ∫(Z − Z̄_j) dW`, the left side of the identity has `𝔼\|δZ_j\|²τ + 𝔼\|ΔM̃_j − ΔM^π_j\|²`, since `𝔼_j[ΔM̃_jΔW_j^*] = 0` and `ΔM^π ⟂ ΔW`. And `𝔼\|M^π_N\|² ≤ 2𝔼\|M̃_N − M^π_N\|² + 2R_π`. So (A.28) holds with other constants. No coefficient adaptedness is needed for this step. Typo: a missing `𝔼` (line 5998). | none |
