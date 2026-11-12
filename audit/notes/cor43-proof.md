# Corollary 4.3 and Remark 4.3 with adapted coefficients: the proofs in Lean

Corollary 4.3 of arXiv v3 (Corollary 4.5 of the journal version) and Remark 4.3 (Remark 4.6 of
the journal version). Line numbers are those of the arXiv v3 source. Restatements are mine.

Proved in `MVFBSDEContinuous/Acceptance/Section4DeepBSDE.lean`, each over `propext`,
`Classical.choice` and `Quot.sound`:

| theorem | clause |
|---|---|
| `deep_bsde_adapted` | `cor:deep_bsde`, with adapted coefficients |
| `rmk43_euler_adapted` | `sec4:rmk43-euler`, with adapted coefficients |
| `rmk43_loss_adapted` | `sec4:rmk43-loss`, with adapted coefficients |

Supporting results in the same module:

- `deepTuple_inSN0`: for an adapted generator with (H.1)(2), (H.1)(3) and measurable trial
  functions of linear growth, the output `(X̂, Ŷ, Ẑ, 0)` lies in `𝒮_N^0`, for every `N ≥ 1`.
- `estimator_deepTuple`: `ℰ_π(X̂, Ŷ, Ẑ)` equals the terminal loss, for every `N` and every
  generator, with no hypothesis at all.
- `deep_euler_bound`: the Euler stability of Remark 4.3 for every `N ≥ 1`, with the constant
  `exp(κT) κ`, `κ = 1 + 12 L² (1 + T)`. It depends only on `T` and `L`.
- `euler_gronwall`: the discrete Grönwall step, over the reals.
- `estimator_deep_le`: the bound of `ℰ_π` for one trial in the proof of Remark 4.3.

## Routes

**Corollary 4.3.** The output is in `𝒮_N^0` (`deepTuple_inSN0`), and its estimator is the
terminal loss (`estimator_deepTuple`). So `(4.efficient_T)` of Theorem 4.2 with adapted
coefficients (`efficient_T_adapted`), applied to the output, gives the bound. Its constant and
its threshold are those of Theorem 4.2. They do not depend on the trial. This is the printed
route.

**Remark 4.3, Euler.** Write `δ = u − D` for the solution `u` of (2.1) and the output `D`. Each
step is `δX_{j+1} = (δX_j + τ db_j) + dσ_j ΔW_j` and
`δY_{j+1} = (δY_j − τ df_j) + δZ_j ΔW_j + ΔM_j`. The orthogonal decomposition of one step
(`integral_norm_add_mulVec_sq`, `integral_norm_add_mulVec_add_sq`), Young's inequality with
`ε = 1`, and the Lipschitz bound `𝔼|dφ_j|² ≤ 4L²(𝔼|δX_j|² + 𝔼|δY_j|² + 𝔼|δZ_j|²)` give
`a_{j+1} ≤ (1 + κτ) a_j + κτ 𝔼|δZ_j|² + (𝔼|M_{j+1}|² − 𝔼|M_j|²)` for
`a_j = 𝔼|δX_j|² + 𝔼|δY_j|²`. The forward recursion and `(1 + κτ)^N ≤ e^{κT}` then conclude,
with `a_0 = 𝔼|δY_0|²` and a telescoping sum `𝔼|M_N|²`. This is the printed route (it names
(H.1)(2), Grönwall and `X̂_0 = X^π_0 = ξ₀`). The statement asks for a threshold. The bound
holds for every `N ≥ 1`.

**Remark 4.3, loss.** The equality of the two infima is `estimator_deepTuple`, trial by
trial. For the bound, fix `N` past the thresholds of Theorem 2.5 and Proposition 4.1, and take the
solution `u` of (2.1) on the Brownian grid. For each trial: Theorem 3.1 gives
`ℰ_π ≤ C₃ errorSq(D, u)`. The Euler bound gives `errorSq(D, u) ≤ (C_E + 2) Q` with
`Q = 𝔼|Ŷ_0 − Y^π_0|² + ∑ 𝔼|Ẑ_i − Z^π_i|² τ + 𝔼|M^π_N|²`. Two quasi-triangle inequalities
through `Y_0` and `Z̄_i` give `Q ≤ 2q + 2(ERR_π-terms of u + 𝔼|M^π_N|²)`. Proposition 4.1 bounds
the latter by `C₁(ω̄² + R_π)`. Since the constant is uniform over the trials, the bound passes
to the infimum (`ENNReal.add_iInf`, `ENNReal.mul_iInf_of_ne`). An empty family makes both sides
`∞`. This is the printed route ("by Theorem 3.1 and Proposition 4.1").

## The printed steps: classification

- **`sec4:cor43-step-membership`** (lines 3132–3137). "Linear growth, (H.1)(2), (H.1)(3) and the
  scheme imply the output is in `𝒮_N^0`." True with adapted coefficients, and the paper
  omits routine justification. **Gap relative to the printed hypotheses:** the
  `𝓕_{t_i}`-measurability of `b(t_i, Θ̂_i, ℙ_{Θ̂_i})` and the rest needs the coefficients
  adapted at every argument, which (H.1) does not state (FINDINGS 1). The step cites
  linear growth, but it also needs the measurability of the trial functions. That
  measurability is stated where the families are introduced (lines 3062–3070), not in the
  corollary. **Integrability and measurability justified explicitly in the formal proof:**
  - `y₀(ξ₀)` and `z_i(X̂_i)` are in `L²(𝓕_{t_i})` (measurable function of linear growth of an
    `L²` variable).
  - The law of an `L²` triple lies in `𝒫₂`. This is needed to use the adaptedness hypothesis,
    which is stated for laws in `𝒫₂`.
  - `|φ(θ, μ)| ≤ |φ(0, δ₀)| + L(|θ| + 𝒲₂(μ, δ₀))` gives `L²`.
  - `σ ΔW_i` is in `L²` through the conditional covariance of the driver.
  - The `M` component is zero, so it is trivially a martingale strongly orthogonal to `W`.
- **`sec4:cor43-step-estimator`** (lines 3137–3138). The estimator equals the terminal loss. It
  holds for every `N` and every generator, adapted or not: `X̂_0 = ξ₀` and the residuals vanish
  identically, not just almost surely. Routine.
- **`sec4:cor43-step-apply`** (lines 3138–3140). It applies `(4.efficient_T)`. This holds with
  adapted coefficients, through Theorem 4.2. Routine: the constant and the threshold of
  Theorem 4.2 do not depend on the triple in `𝒮_N^0`, so they serve every trial.
- **Remark 4.3, the Euler display** (lines 3147–3175). Holds with adapted coefficients, for every
  `N ≥ 1`. **Routine justification omitted:** the cross terms of each step vanish. This uses
  three facts: `𝔼_i[ΔW_i] = 0`; `M^π` is a martingale strongly orthogonal to `W`; and
  `𝔼_i[ΔW_i ΔW_i^*] = τ I`. The `𝔼|M^π_N|²` term comes from the orthogonality of the increments of
  `M^π` (telescoping `𝔼|M_{j+1}|² − 𝔼|M_j|²`). **Gap relative to the printed hypotheses:** those
  cross terms vanish only if the coefficients along the output and along `X^π` are
  `𝓕_{t_i}`-measurable, which needs adaptedness (FINDINGS 1). The printed display has no
  threshold. The Lean statement has one (`∃ N₀`), which only weakens it, and the proof takes
  `N₀ = 0`.
- **Remark 4.3, the equality of the infima** (lines 3180–3184). Holds for every `N`, by
  `estimator_deepTuple`.
- **Remark 4.3, the bound of the loss** (lines 3184–3197). Holds with adapted coefficients.
  **Routine justification omitted:**
  - the existence of `(X^π, Y^π, Z^π, M^π)` (Theorem 2.5, large `N`);
  - the two quasi-triangle inequalities through `Y_0` and `Z̄_i`, whose measurability is
    justified explicitly (`Y_0` is `𝓕_0`-measurable, `Z̄_i` is a conditional expectation);
  - the reading of `Y_0` and `Z̄` from the `i = 0` term and the `Z` sum of `ERR_π`;
  - one constant for all trials, so that the bound passes to the infimum.

  Theorem 3.1 brings in `𝔼|M^π_N|²`, which Proposition 4.1 bounds. No typo found.

## The clauses as printed (without adaptedness)

`deep_bsde`, `rmk43_euler` and `rmk43_loss` stay **undecided**: neither proved nor refuted.
- The printed route fails without adaptedness. The output need not be adapted, so it need not
  be in `𝒮_N^0`, and Theorems 3.1, 3.2, 4.2 and Proposition 4.1 are used only with adaptedness.
- Only one link holds for every generator: the estimator equals the terminal loss
  (`estimator_deepTuple`).
- The hint that adaptedness may not matter does not apply. It would apply if the coefficients
  were deterministic, but the clauses quantify over random generators, so a counterexample
  needs a non-adapted random coefficient.
- The known counterexamples do not transfer. Those for Theorems 3.1 and 3.2 read the noise of
  the current grid step. (H.2) asks for a modulus of continuity in time that is uniform in the
  state. So the non-adapted part of a coefficient that grows with the state must be constant in
  time. A fixed generator then cannot read the current step for every `N`.
- Also, if (1.1) is to have an adapted solution, the non-adapted part must vanish along that
  solution.
- A counterexample would need a time-constant anticipating factor `h(ω)`, acting off the exact
  solution, that makes the Deep BSDE output's terminal loss tend to zero while `ERR` stays
  bounded below. Whether such an `h` exists is open. I expect a construction or a proof to
  need anticipating stochastic calculus. Until then the printed clauses carry neither
  `accept` nor `refute`.
- `rmk43_euler` and `rmk43_loss` as printed are also vacuous at every `N` where (2.1) has no
  solution. Without adaptedness that can happen (FINDINGS 1, Theorem 2.5).
