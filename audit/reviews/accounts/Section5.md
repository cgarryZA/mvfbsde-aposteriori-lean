## Section 5 (`MVFBSDEContinuous/PaperSpec/Section5.lean`): the author's account

Written by the statement author, for reviewers to read after their verdict. It is not a review.
Line numbers are those of the arXiv v3 source; equation numbers are those the arXiv v3 source
produces ((5.1) the linear MV-FBSDE, (5.2) its decoupling field, (5.3) and (5.4) the hybrid
scheme and its forward pass, (5.5) the true error, (5.6) the estimator of the hybrid scheme,
(5.7) the choice of `N, K, Λ`, (5.8) the Cucker–Smale MV-FBSDE, (5.9) its kernel, (5.10) the
two-dimensional terminal loss, (5.11) the `β = 0` solution, (5.12) the reduced terminal loss).
All restatements are mine. The readings are rows 65–74 of `audit/READINGS.md`.

### Choices common to every proposition

- **Setting.** Each proposition quantifies, inside itself, the parameters with the conditions
  the paper prints (`x_0, T, c_α, σ, c_x, h̄ > 0` for (5.1), l. 3281; `n ≥ 1`, `T > 0`, `γ > 0`
  and `σ ∈ ℝ^{n×n}` for (5.8), l. 3863–3864), then a probability space and a Brownian setting
  `S` (dimension one for (5.1), `n` for (5.8)). (H.1) is asked for `S.filtration`. Nothing in
  Section 5 constrains `c_g`; the statements leave it free.
- **Solutions.** "The solution" is every triple with `SolvesMVFBSDE` for the example's
  generator and initial value, as in Section 4. Claims about `Z` are `dt ⊗ dP`-a.e. on
  `[0, T] × Ω`, the only sense in which (1.1) determines `Z`.
- **Estimator.** "(1.2)" is `introEstimator` on the uniform grid with `W = S.gridW T N`; the
  laws inside it are exact laws, not the particle approximations of the experiments.
- **Squared quantities** in `ℝ≥0∞` throughout; the one real division in a statement is in the
  explicit functions `η`, `η̄` (below).

### Section 5.1

**`lq_H1` (as printed) and `lq_H1_pos_cg` (corrected).** l. 3294–3305: if
`-c_x + h̄²/(4c_α) < 0`, (5.1) satisfies (H.1) with `G = 1`, `α = c_g`, `β₁ = 0`,
`β₂ = c_x - h̄²/(4c_α)`. The proposition fixes exactly those constants and asks `∃ L` after the
setting (the paper names no `L`; `L` after the space is the weaker reading). As printed it is
false: with `β₁ = 0`, (H.1)(1)'s condition `α + β₁ > 0` is `c_g > 0`, which the paper does not
assume (FINDINGS 5); the refutation takes `c_g = 0` and all other parameters `1`. The corrected
clause adds `c_g > 0` and is proved (`lqGenerator_assumptionH1`) with
`L = 1/c_α + c_x + h̄/c_α + |c_g|` on every filtered probability space. The proof is the
paper's Young argument: the inner products reduce to
`-(1/c_α) 𝔼|δY|² - c_x 𝔼|δX|² - (h̄/c_α) ⟨𝔼δY, 𝔼δX⟩`, and Jensen (`|𝔼F|² ≤ 𝔼|F|²`) with
`|h̄ ab| ≤ a² + h̄² b²/4` gives the bound; the Lipschitz bound in the law uses
`|∫ y dμ₁ - ∫ y dμ₂| ≤ 𝒲₂(μ₁, μ₂)` (`norm_integral_sub_le_wasserstein2`). Classification: the
printed claim omits a needed hypothesis (`c_g > 0`); the argument "one can easily check by
Young's inequality" is a routine justification omitted, and correct once `c_g > 0`.

**`lq_H2`.** "(H.2) is clearly satisfied", proved with the modulus `0`.

**`lq_decouple`, `lq_mean_Y`, `lq_Z`** (stated, not proved). For every solution of (5.1):
`Y_t = η_t X_t + ξ_t` a.s. for each `t ∈ [0, T]`; `𝔼[Y_t] = x_0 η̄_t e^{-(1/c_α)∫_0^t η̄}`;
`Z = σ η` `dt ⊗ dP`-a.e. The functions are transcribed (`lqEta`, `lqXi`, `lqEtaBar`), with the
undefined `C = C_x` read as `c_x` (a typo). Junk: the denominators of `η` and `η̄` can vanish at
some `t` when `c_g` is negative (for `η` only if `c_g < -√(c_x c_α)` and `T` is large); there Lean's
`x / 0 = 0` gives a value the paper never assigns. The statements do not exclude this case,
because the paper puts no condition on `c_g`; a reviewer may prefer a clause with `c_g ≥ 0`, on
which both denominators are nonzero. I checked the formulas only against the ODEs they should
solve (the inventory's notes record a numerical check of the Riccati equation and of the mean
ODE); I did not check the citation's derivation. A proof needs: Itô's formula for
`η_t X_t + ξ_t` (to show that the affine process with `Z = σ η` solves (5.1) with the same
`X`), uniqueness of the solution of (5.1) in `ℳ²` (cited by the paper under (H.1), so only for
`c_g > 0`), the ODE for the mean `(𝔼X, 𝔼Y)` and the explicit solution of two Riccati equations.
LevyStochCalc's Itô integral is available, but not an Itô formula for products with
deterministic `C¹` functions. Classification of the printed derivation: routine justification
omitted (cited to a textbook).

**`lq_true_error`** (stated, not proved). (5.5): the grid error of the hybrid output equals the
same expression with `X` replaced by `X^MS` and `Y_{t_i}`, `Z_i` by `η_{t_i} X^MS_i + ξ_{t_i}`,
`σ η_{t_i}`, up to `O(N^{-2})`. Readings: `Z_i` is `Z̄_i` (the left side is `errGrid`); a
numerical solution is given for each `N` (indicator basis, `K_N ≥ 3`, arbitrary weights);
`O(N^{-2})` is `∃ C` after the family, both inequalities in `[0, ∞]`. I think this claim is
false as printed, though I have not refuted it in Lean: the difference of the two squared
errors is `𝔼[(X - X^MS)(X + X^MS - 2X̂)]`, which Cauchy–Schwarz bounds by
`O(N^{-1}) · (𝔼|X^MS - X̂|²)^{1/2} + O(N^{-2})`, and its first part does not vanish in general
(for constant decoupling functions, `𝔼[X_{t_i} - X^MS_i]` is the weak error of the Euler scheme
of a linear ODE with time-dependent coefficients, of exact order `N^{-1}`, multiplied by
`𝔼[X + X^MS - 2X̂]`, of order one). Only the squared distance `𝔼|X_{t_i} - X^MS_i|²` is
`O(N^{-2})` (strong order one for additive noise). The `Z` part differs by `|Z̄_i - σ η_{t_i}|`
of order `N^{-1}` in the same way. Classification: a false step (the error of an approximation
of order `N^{-1}` in the root-mean-square is turned into an `O(N^{-2})` error of the squared
quantities); harmless for the experiments, where the errors are much larger. A refutation
needs the solution of (5.1) (so `lq_decouple`), an explicit family (constant `ŷ`, `ẑ`) and the
exact Euler weak error.

**`lq_euler_milstein`** (proved). For the drift `-(1/c_α)(η_t x + ξ_t)` and constant diffusion
`σ`, one Milstein step `x + aτ + bΔw + ½ b ∂_x b (Δw² - τ)` equals the Euler step, since
`∂_x b = 0`. The claim "which coincides with the Milstein scheme here" is stated for every
`η`, `ξ` (they enter only the drift).

**`lq_error_estimate`** (proved). (5.6): for the hybrid output with any weights, (1.2) equals
`max_{i<N} 𝔼|Ŷ_{i+1} - Ŷ_0 + ∑_{j≤i} ((c_x X̂_j + (h̄/c_α) 𝔼Ŷ_j) τ_N - Ẑ_j ΔW_j)|²`. The proof:
`X̂_0 = x_0`, `Ŷ_N = c_g X̂_N` and the forward recursion is the Euler step with
`b(Θ̂_j) = -(1/c_α) Ŷ_j`, so three terms vanish; in the fourth, `∫ y dℙ_{Θ̂_j} = 𝔼[Ŷ_j]`
needs `Θ̂_j` measurable, which holds because indicator bases and the Brownian grid values are
measurable (`Examples5/Measurable.lean`). Weights are deterministic (READINGS 70).

**`lq_parameters`** (proved). The values `x_0 = T = 1`, `c_α = 10/3`, `σ = 0.7`, `c_x = h̄ = 2`,
`c_g = 0.3` satisfy `-c_x + h̄²/(4c_α) = -1.7 < 0` and (H.1) with the constants of `lq_H1`
(here `c_g > 0`, so the corrected clause applies). The paper's "hence (H.1) holds" is true for
these values.

### Section 5.2

**`cs_linear_H1_H2` (as printed) and `cs_linear_H2_not_H1` (corrected).** l. 3889–3891: for
`β = 0`, (5.8) is linear and "satisfies (H.1) and (H.2)". As printed, with `∃` constants for
(H.1) and `∃` modulus for (H.2), for every `n, T, γ, σ` and `𝓕_0`-measurable square-integrable
`x_0, v_0`. It is false (FINDINGS 4): `csGenerator_not_monotone` shows (H.1)(1) fails for every
`G, α, β₁, β₂`. Deterministic inputs that differ only in `z` leave `b`, `σ`, `f` unchanged (they
do not depend on `z`, and their integrals against the Dirac laws see only `x` and `y`), so
`0 ≤ -β₁ |Gᵀ δz|²` forces `β₁ ≤ 0`; deterministic inputs with `y = z = 0` that differ in the
state make the `b`-term vanish (it is paired with `Gᵀ δy = 0`) and `f = 0` at both (all
gradient terms are gradients of `⟨·, 0⟩`, and `2(v - ∫ v' dδ) = 0`), so `0 ≤ -β₂ |G δx|²`
forces `β₂ ≤ 0`; `G ≠ 0` because it has full rank, and `β₁ + β₂ > 0` fails. The argument works
for every `β`, not only `β = 0`; only `β = 0` is stated. The corrected clause states (H.2)
(modulus `0`) and that (H.1) fails for every constant; both proved. Classification: a false
claim (no argument printed). Consequence: no theorem of the paper covers the experiments of
Section 5.2; the paper's hedge at l. 3906 ("(H.1) may not hold for general `β, γ > 0`") is
consistent with this but weaker.

**`cs_terminal`** (proved). (5.10), for `n = 1` (the two-dimensional experiments): for the
deep BSDE output from any measurable trial functions, (1.2) equals
`𝔼|Ŷ¹_N|² + 𝔼|Ŷ²_N - 2(V̂_N - 𝔼V̂_N)|²`. Stated for every `β ≥ 0`, `γ > 0`, `σ`, `T`, `N`
(the identity does not depend on the experiment's values `β ∈ {1, 10}`, `γ = 0.3`). Proof: the
Section 4 identity "estimator = terminal loss" (`estimator_deepTuple`) and the measurability of
`X̂_N`, which needs the coefficients of (5.8) measurable in the state for each finite law: the
gradient terms are measurable by `measurable_fderiv_with_param` (the kernel is continuous), the
integrals by `StronglyMeasurable.integral_prod_right'`. Without measurability the identity can
fail in Lean (the law of a non-measurable map is `0`), which is why the trial functions are
asked measurable, as Corollary 4.3 asks.

**`cs_Y1_zero`, `cs_3d`, `cs_reduction`** (stated, not proved). For `β = 0` and every solution
of (5.8): `Y¹ = 0` (a.s. at each `t`) and `Z¹ = 0` (`dt ⊗ dP`-a.e.); for every `a` solving
`a' - 2a - a²/(2γ) + 2 = 0` on `[0, T]` with `a_T = 2`, `Y²_t = a_t(V_t - 𝔼V_t)` and `Z² = σ a`;
`(V, Y², Z²)` solves `csReduced` from `v_0`. Typos in the passage: "`Y²_T = 0`" for `Y¹_T = 0`,
and `α` for `a`. The reduced system is not printed; `csReduced` is my derivation from (5.8)
(`b = 𝔼V - v - y/(2γ)`, `f = -y + 𝔼Y + 2(v - 𝔼V)`, `g = 2(v - ∫ v' dν)`), and a reviewer
should check it. The derivation of `cs_3d` in the inventory notes (ansatz `U = V - 𝔼V`,
`𝔼Y² = 0`) agrees with the printed Riccati equation. Proofs need: for `cs_Y1_zero`, that
`Y¹_t = -(∫_t^T Z¹ dW)` (here `f¹ = 0` since the kernel does not depend on positions) is
`𝓕_t`-measurable with conditional mean `0`, and Itô's isometry; for `cs_3d`, Itô's formula and
uniqueness of the solution, which the paper cannot cite from Section 4 since (H.1) fails; for
`cs_reduction`, the block structure of the Itô integral of `Z`. Classification: routine
justification omitted, except that the uniqueness `cs_3d` relies on is not covered by the
paper's cited results (gap).

**`cs_terminal_3d`** (proved). (5.12): for the deep BSDE output of `csReduced` from any
measurable trial, (1.2) equals `𝔼|Ŷ²_N - 2(V̂_N - 𝔼V̂_N)|²`. Line 4032 refers to (5.10) for this
estimator where (5.12) is meant (typo).

### Definitions (rows 65–74)

`lqGenerator`, `lqInit`, `oneVec`, `oneMat` (5.1); `csGenerator`, `csInit`, `csDiffusion`,
`fstHalf`, `sndHalf`, `pairVec` (5.8); `csKernel` (5.9); `weightField`, `hybridX`, `hybridY`,
`hybridZ` (hybrid scheme); `indicatorBasis`; `picardPaths`, `extendedField`, `IsPicardUpdate`,
`IsPicardIteration` (Picard–LSMC); `nkN`, `nkK`, `nkΛ` (5.7); `csSigma`, `IsUniformUnitCube`
(parameters of Section 5.2). Further definitions that only statements use: `lqEta`, `lqXi`,
`lqEtaBar`, `eulerStep`, `milsteinStep`, `lqDrift`, `lqXMS`, `csReduced`, `IsCsRiccati`.

### Witnesses

`lq_H1_pos_cg_hypotheses`, `lq_H2_hypotheses`, `lq_error_estimate_hypotheses`: the parameter
values of Section 5.1 (with `N = 2`, `K = 3`) and a complete space with a Brownian setting in
dimension one. `cs_linear_H2_not_H1_hypotheses`, `cs_terminal_3d_hypotheses`,
`cs_terminal_hypotheses`: `n = 1`, `γ = 0.3`, `β = 1`, the initial values `e₁` (in `L²(𝓕_0)`)
and the measurable trial with `y₀ = 0` and `z_i` constant. The statements about the solutions of
(5.1) and (5.8) (`lq_decouple`, `lq_mean_Y`, `lq_Z`, `lq_true_error`, `cs_Y1_zero`, `cs_3d`,
`cs_reduction`) have no witness: one needs a solution of (5.1) (for `c_g > 0`, the affine
process `X` of the decoupled forward SDE with `Y = ηX + ξ`, `Z = ση`, which requires the Itô
formula above) or of (5.8) with `β = 0` (the same with the Riccati function `a`), and, for
`cs_3d`, a solution `a` of the Riccati problem (the inventory's notes argue that it exists on all of
`[0, T]`; not checked in Lean).

### The `totalised` warnings of `machinechecked check`

- **Division.** Every division in `lq_H1`, `lq_H1_pos_cg`, `lq_parameters`,
  `lq_error_estimate` is by `c_α > 0`, `4 c_α > 0` or a numeral; in `lq_true_error` also by
  `N² ≥ 1`. The divisions inside `lqEta`, `lqEtaBar` (reached through `lq_decouple`,
  `lq_mean_Y`, `lq_Z`, `lq_true_error`) can be by zero for negative `c_g` (see above); this is
  the one junk case the statements leave open, deliberately, because the paper does.
- **Bochner integrals.** `𝔼[Y_s]`, `𝔼[V_t]`, `𝔼[V̂_N]`, `𝔼[Ŷ_j]` are means of square-integrable
  variables wherever the paper uses them (the hybrid output and the deep output are bounded
  affine images of Gaussian increments with measurable step functions, or of an `L²` initial
  value; `Y_s`, `V_t` of an `ℳ²` solution are square integrable for a.e. `s`, and the
  statements are about solutions of the paper's class). In `cs_terminal`, `cs_terminal_3d` and
  `lq_error_estimate` the same Bochner integral appears on both sides of the identity once the
  law is pushed forward (the proofs use only measurability), so a non-integrable junk value
  could not make them true by accident.
