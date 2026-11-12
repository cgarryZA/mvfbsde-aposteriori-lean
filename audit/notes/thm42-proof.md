# Theorem 4.2 with adapted coefficients: the proof in Lean

Theorem 4.2 of arXiv v3 (Theorem 4.3 of the journal version). Line numbers are those of the
arXiv v3 source. Restatements are mine.

Proved in `MVFBSDEContinuous/Acceptance/Section4Estimates.lean`, each over `propext`,
`Classical.choice` and `Quot.sound`:

| theorem | clause |
|---|---|
| `a_posterior_conts_errGrid_adapted` | `sec4:thm42-errpi`, with adapted coefficients |
| `reliable_T_errGrid_adapted` | `eq:reliable_T`, with `ERR_π` and adapted coefficients |
| `efficient_T_adapted` | `eq:efficient_T`, with adapted coefficients |
| `a_posterior_conts_adapted` | `thm:a_posterior_conts`, with adapted coefficients, without the bound by `ERR` |

All four come from `thm42_bounds_adapted`, which gives the three true bounds under one constant
and one threshold. The lemma `errCont_le_two_mul` (`MVFBSDEContinuous/Estimates/Triangle.lean`)
is the printed step `ERR ≤ 2(ERR_π + R_π)`.

## Route

Fix the data, the solution `(X, Y, Z)` of (1.1) and `N` beyond the thresholds of Theorem 2.5,
Theorem 3.2 and Proposition 4.1 (all with adapted coefficients, all proved). Let `u` be the
solution of (2.1) on the Brownian grid (Theorem 2.5), `û = (X̂, Ŷ, Ẑ, 0)`, and
`g = (X_{t_i}, Y_{t_i}, Z̄_i, 0)`. Write `D` for the distance of the components `(X, Y, Z)` of two
tuples (`tripleErrorSq`), so that `ERR_π = D(g, û)` and `errorSq(û, u) = D(û, u) + 𝔼|M^π_N|²`.

If `R_π = ∞` every right side is `∞`. Otherwise `g ∈ 𝒮_N` (`ItoStep.inSN_gridTuple`), so the
differences of `g`, `û`, `u` are measurable and `D(a, c) ≤ 2 D(a, b) + 2 D(b, c)` applies.

1. `ERR_π ≤ 2 D(g, u) + 2 D(u, û) ≤ 2 C₁ (ω̄² + R_π) + 2 C₂ ℰ_π` (Proposition 4.1, Theorem 3.2).
   This is the printed route.
2. `ℰ_π ≤ C₃ (D(û, u) + 𝔼|M^π_N|²) ≤ C₃ (2 ERR_π + 2 (D(g, u) + 𝔼|M^π_N|²))
   ≤ C₃ (2 ERR_π + 2 C₁ (ω̄² + R_π))` (Theorem 3.1, Proposition 4.1). This is **not** the
   printed route (the printed one goes through the residuals `A_i`, `B_i`). It needs `N` large,
   which the statement allows. Proposition 4.1 supplies the `𝔼|M^π_N|²` term that Theorem 3.1
   brings in.
3. `ERR ≤ 2 R_π + 2 ERR_π`, then step 1.

## The printed proof (lines 2772–2998): classification

- **`sec4:thm42-step-triangle`** (2789–2790), `ERR ≤ 2(ERR_π + R_π)`. Holds (`errCont_le_two_mul`).
  The paper leaves the measurability of `X_{t_i} − X̂_i`, `Y_{t_i} − Ŷ_i` and `Z̄_i − Ẑ_i` implicit.
  The formal proof justifies it explicitly. It comes from `g ∈ 𝒮_N`, which needs `R_π < ∞`.
  The case `R_π = ∞` is trivial. The `Z` part uses `(a + b)² ≤ 2a² + 2b²` under `dt dP` and
  `|[t_i, t_{i+1}]| = τ_N`.
- **`sec4:thm42-step-reduction`** (2791–2793). The implications are valid. `(4.efficient_T)` for
  `ERR_π` and the triangle step give it for `ERR`. `(4.reliable_T)` for `ERR` gives it for
  `ERR_π`. But the second target is false (FINDINGS 3; refuted in
  `Section4Refutations.lean`). So the printed proof proves the "Moreover" bound
  `ℰ_π ≤ C(… + ERR_π)` only by way of a false statement. **Gap** for that bound; it is repaired
  below.
- **`sec4:thm42-step-split`** (2797–2838). Holds: the quasi-triangle inequality through the
  discrete solution. Routine justification omitted: existence of the discrete solution
  (Theorem 2.5, so `N` large and adapted coefficients) and measurability of the differences
  (justified explicitly, as above). Typo: an extra `]` before `τ_N` in the `Z` sums (as in the
  definition of `ERR_π`, line 2538).
- **`sec4:thm42-step-combine`** (2839–2847). Holds, with adapted coefficients (Theorem 3.2 and
  Proposition 4.1 need them). Routine justification omitted: `𝒮_N^0 ⊂ 𝒮_N` with `M̂ = 0`; the
  second bracket is at most `errorSq(û, u)` (the term `𝔼|M^π_N|²` is dropped); and one threshold
  serves both results.
- **`sec4:thm42-step-residual-identity`** (2849–2896). Holds. It writes each residual through
  the integral form of (1.1) split over the cells. **Typo**: the `𝔼` is missing before the
  bracket of the backward maximum (line 2881).
  Not formalised: the formal proof does not use the printed route for this bound.
- **`sec4:thm42-step-lipschitz-g`** (2897–2937). Holds: the Lipschitz bound of `g` in `(x, μ)`,
  `𝒲₂² ≤ 𝔼|·|²` and `(a + b + c)² ≤ 3(a² + b² + c²)`. The maxima run over `i ∈ 𝒩 = {0, …, N}`.
  Routine.
- **`sec4:thm42-step-A1`** (2938–2949). The Itô isometry is applied to
  `σ(t_j, Θ̂_j, ℙ_{Θ̂_j}) − σ(t, Θ_t, ℙ_{Θ_t})`. That needs this integrand to be adapted, so it
  needs the coefficients adapted at every argument, which (H.1) does not state (FINDINGS 1).
  **Gap** relative to the printed hypotheses. With the hypothesis it is routine. The paper also
  leaves implicit that the time integrand is jointly measurable, or has a measurable majorant
  (`audit/notes/prop41-proof.md`).
- **`sec4:thm42-step-A2`** (2951–2958). Holds: (H.2), then (H.1)(2), then `𝒲₂² ≤ 𝔼|·|²`. Routine.
  Extending the sum from `j ≤ i` to `j ≤ N − 1` uses only nonnegativity.
- **`sec4:thm42-step-A3`** (2960–2965). Holds. In fact `∑_j ∫ 𝔼|Θ_t − Θ̂_j|² dt ≤ max(T, 1) ERR`
  directly, since `ERR` is the supremum of `𝔼|X_t − X̂_j|²` over the same cells plus the same
  `Z` sum; `R_π` is not needed. With `ERR_π` in place of `ERR` it holds through the triangle
  step.
- **`sec4:thm42-step-B1`–`B3`** (2967–2995). Hold as for `A`. The Itô isometry for `Ẑ_j − Z_t`
  needs only `Ẑ_j ∈ L²(𝓕_{t_j})` (from `𝒮_N^0`) and `Z` an Itô integrand, not adapted
  coefficients.
- **`sec4:thm42-step-summarize`** (2996–2997). **False step, confirmed.** It needs
  `max_{i ∈ 𝒩} (𝔼|δX_i|² + 𝔼|δY_i|²) ≤ C(ω̄(τ_N)² + R_π + ERR)`. For `i < N`, `𝔼|X_{t_i} − X̂_i|²` is
  a term of `ERR` (take `t = t_i`), but `X̂_N` and `Ŷ_N` never enter `ERR`. Counterexample (the
  instance of `Section4Refutations.lean`): the linear generator, the solution `X = Y = Z = 0`,
  and the triple that is zero except `X̂_N = e₁`. Then `ω̄ = 0`, `R_π = 0` and `ERR = 0`, while
  `𝔼|δX_N|² = 1`. With `ERR_π` in place of `ERR` the step holds: the maximum over `i ∈ 𝒩` is the
  first term of `ERR_π`. Then A3 and B3 through the triangle step give the corrected bound
  along the printed route.

So the printed route for `(4.efficient_T)` and its `ERR_π` form is sound with adapted
coefficients. The printed route for the bound of `ℰ_π` survives with `ERR_π` once the
summarizing step uses `ERR_π`. The formal proof of that bound takes the shorter route of step 2
above.

## Justified explicitly in the formal proof

- `X_{t_i}, Y_{t_i}, Z̄_i ∈ L²(𝓕_{t_i})` when `R_π < ∞` (from Proposition 4.1's infrastructure),
  hence the measurability every quasi-triangle inequality needs.
- The splitting of the lower integral `∫⁻ ω ∫⁻_{t_i}^{t_{i+1}} (2|Z_t − Z̄_i|² + 2|Z̄_i − Ẑ_i|²) dt`,
  which needs the measurability of the second summand in `ω`.
- The existence of the discrete solution on the Brownian grid (Theorem 2.5 with adapted
  coefficients and `BrownianSetting.isDrivingMartingale_gridW`).
