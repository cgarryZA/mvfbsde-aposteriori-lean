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

**`lq_decouple`, `lq_mean_Y`, `lq_Z`** (the printed decoupling and `Z = ση`: proved for every
`c_g`, last section; the printed mean: proved where `η̄` has no pole, undefined beyond it). For
every solution of (5.1): `Y_t = η_t X_t + ξ_t` a.s. for each `t ∈ [0, T]`;
`𝔼[Y_t] = x_0 η̄_t e^{-(1/c_α)∫_0^t η̄}`; `Z = σ η` `dt ⊗ dP`-a.e. The functions are
transcribed (`lqEta`, `lqXi`, `lqEtaBar`), with the undefined `C = C_x` read as `c_x` (a typo).

Where the printed formulas can fail to be defined. The paper puts no condition on `c_g`. With
`a = √(c_α c_x)` and `E = e^{2√(c_x/c_α)(T-t)} ≥ 1`, the denominator of `η` is
`a - c_g + (a + c_g) E`, which is at least `2a > 0` when `c_g ≥ -a` but vanishes at
`E = (c_g - a)/(c_g + a)` when `c_g < -a`, i.e. inside `[0, T]` once `T` is large. Likewise the
denominator `δ⁻E - δ⁺ - c_g (E - 1)/c_α` of `η̄` is negative for `c_g ≥ 0` and vanishes inside
`[0, T]` for `c_g < c_α δ⁻` and large `T`. At such a point Lean's `x / 0 = 0` gives `η`, `η̄` a
value the paper never assigns, and the Riccati equations fail there. Where `η` has a pole, (5.1)
has no solution, so the printed decoupling and `Z = ση` hold vacuously there (last section).
Where `η̄` has a pole and `η` none, a solution exists and the printed mean formula has no value
(below). The restrictions to `0 ≤ c_g` (the paper's experiments use `c_g = 0.3`) and to the
no-pole ranges are proved; the exact ranges are in "The range of `c_g`" below.

Proofs (`Acceptance/Section5Solutions.lean`; axioms `propext`, `Classical.choice`,
`Quot.sound`). No Itô formula and no FBSDE uniqueness theorem is used. For `A ∈ 𝓕_t`,
`x(u) = 𝔼[1_A X_u]` and `y(u) = 𝔼[1_A Y_u]` solve on `[t, T]` the equations of (5.1) with the Itô
integrals removed (they are martingales and `A ∈ 𝓕_u`): `x' = -y/c_α`,
`y' = -(c_x x + (h̄/c_α) ℙ(A) 𝔼[Y_u])`, `y_T = c_g x_T`. The integrating factor
`e^{-(1/c_α)∫_t^· η}` and `η' = η²/c_α - c_x`, `η_T = c_g` give `y_t = η_t x_t + ℙ(A) ξ_t`, i.e.
`𝔼[1_A Y_t] = 𝔼[1_A(η_t X_t + ξ_t)]` for all `A ∈ 𝓕_t`, hence the decoupling a.s. With `A = Ω`
and `t = 0`, `m - η̄ p` solves a linear equation with zero terminal value and then `p` solves
`p' = -(η̄/c_α) p`, giving the mean. For `Z`: `M_u - M_t - σ η_u (W_u - W_t)` (with
`M = ∫ Z dW`) equals `-(η_u/c_α)∫_t^u Y + (η_u - η_t) X_t + (ξ_u - ξ_t) + ∫_t^u f`, whose second
moment is `O((u - t) 𝔼∫_t^u (X² + Y²) + (u - t)²)`; on a grid, the Itô isometry against the Euler
sum of the step process `σ η(t_{j+1})` and the orthogonality of martingale increments give
`𝔼∫_0^T |Z - σ η|² = O(N^{-1}) + o(1)`, hence `0` (`ItoStep.ae_eq_of_increment_bound`).
Classification of the printed derivation: routine justification omitted (cited to a textbook),
and a missing hypothesis on `c_g` (gap) for the explicit formulas.

**`lq_true_error`** (as printed: refuted, `lq_true_error_bounded_proper`, below). (5.5): the
grid error of the hybrid output equals the same expression with `X` replaced by `X^MS` and
`Y_{t_i}`, `Z_i` by `η_{t_i} X^MS_i + ξ_{t_i}`, `σ η_{t_i}`, up to `O(N^{-2})`. Readings: the left
side is
`errGridAt` (READINGS row 75), the error at the grid times, with `X_{t_i}`, `Y_{t_i}` the values
of the given solution and `Z_{t_i}` the explicit version `σ η_{t_i}` that the paper has just
given (lines 3335–3338): a solution's `Z` is determined only `dt ⊗ dP`-almost everywhere, so its
value at a grid time is not determined, and the conditional average `Z̄_i` of `errGrid` would
add a term of order `N^{-1}` that the paper does not print. With this reading the two control
sums are identical. A numerical solution is given for each `N` (indicator basis, `K_N ≥ 3`,
arbitrary weights); `O(N^{-2})` is `∃ C` after the family, both inequalities in `[0, ∞]`.

Why it is false: with `e_i = X_{t_i} - X^MS_i` and `Y_{t_i} = η_{t_i} X_{t_i} + ξ_{t_i}`,
the `i`-th term of the left side minus that of the right side is
`2𝔼[e_i (X^MS_i - X̂_i)] + 𝔼|e_i|²` plus `η_{t_i}` times the same with `Ŷ`. `𝔼|e_i|² = O(N^{-2})`
(strong order one, additive noise), but the cross term is `O(N^{-1})` times the error of the
numerical solution, and its mean part `𝔼[e_i] 𝔼[X^MS_i - X̂_i]` does not vanish: `𝔼[e_i]` is the
Euler weak error of the mean equation, of exact order `N^{-1}`. A numerical check (exact Gaussian
moments on a fine grid, `FINDINGS` item 15) with a fixed bounded family (`ŷ ≡ -5`, `ẑ ≡ 0`, `K = 3`)
gives a difference `-28.0/N`. Cauchy–Schwarz alone would only bound the difference; the Lean
refutation below proves a lower bound on the weak error at an explicit solution.

**`lq_true_error_relative`** (corrected; proved, `Acceptance/Section5Strong.lean`, the route in
`audit/notes/sec5-proofs.md`). For `c_g ≥ 0`, a constant `C` chosen before the family gives
`|lhs - rhs| ≤ C(N^{-1} rhs^{1/2} + N^{-2})`. Mathematically:
the triangle inequality in `L²(Ω; ℝ²)` at each `i` gives `|√L_i - √R_i| ≤ ε_N` with
`ε_N² = max_i (1 + η_{t_i}²) 𝔼|e_i|² = O(N^{-2})`, hence `|max L - max R| ≤ 2ε_N √(max R) + ε_N²`,
and the control sums cancel. It needs the decoupling `Y = ηX + ξ` (`lq_decouple`) and the strong
order of the Euler scheme. `c_g ≥ 0` is added because that is where the explicit formulas are
known to have no pole (the review's argument); for `c_g < 0` the denominators of `η` can vanish.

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

**`cs_Y1_zero`** (proved, no witness). The proof (`Examples5/CuckerSmaleY1.lean`): for `β = 0` the
kernel is `v' - v`, so the first halves of the driver and of the terminal function vanish
identically (gradients of functions constant in the position); the first half of the backward
equation then reads `Y¹_t = -(M_T - M_t)` a.s., `M` the first rows of `∫ Z dW`, each a martingale
for `𝔽` (LevyStochCalc's martingale property for `𝔽₊`, and `𝔽` is right-continuous). `Y¹_t` is
`𝓕_t`-measurable (`Y ∈ ℳ²`), so it equals its conditional expectation, which is `0`. At `t = 0`,
`M_T = M_0 = 0` a.s., and the Itô isometry with the orthogonality of integrals against distinct
coordinates gives `𝔼 ∫_0^T |Z¹|² = 0`. No witness: it needs a solution of (5.8).

**`cs_3d`, `cs_reduction`** (proved, with witnesses). For `β = 0` and every solution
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

Proofs (`Acceptance/Section5Solutions.lean`; axioms `propext`, `Classical.choice`, `Quot.sound`;
not reviewed). `cs_reduction` (`Examples5/CuckerSmaleReduction.lean`): `Y¹ = 0` for a.e. `s` and
a.e. `ω` (from `cs_Y1_zero` and Fubini), the velocity gradients of the kernel `v' - v` are `-y²`
and `y²'`, the position gradients vanish, the law integrals are means, and the second half of
`∫ H dW` is the integral of the lower block of `H`. `cs_3d`: neither uniqueness under (H.1) nor
Itô's formula is used. Tested against `A ∈ 𝓕_t`, a coordinate of the reduced system is a linear
two-point problem; with `A = Ω`, `𝔼[Y²] = 0` and `𝔼[V]` is constant; then `u = 𝔼[1_A V] - ℙ(A)𝔼V`,
`y = 𝔼[1_A Y²]` satisfy `y = a u` by the Riccati equation and an integrating factor, for every
`a` with `IsCsRiccati` (`Examples5/CuckerSmale3d.lean`). For `Z² = σ a`: the increments of
`∫ Z² dW` against `σ a_u (W_u - W_t)` are `a_u ∫_t^u b + (a_u - a_t)(V_t - 𝔼V) + ∫_t^u f`, of second
moment `O((u - t) 𝔼∫_t^u (|V|² + |Y²|² + 1) + (u - t)²)`, and `ItoStep.ae_eq_of_increment_bound`
concludes (`Examples5/CuckerSmaleControl.lean`). Witnesses: `σ = 0`, `x_0 = v_0 = 0`, the zero
solution, and for `cs_3d` with `γ = 1/3`, `T = 1` the explicit Riccati solution
`a_t = (2/3 + 2q_t)/(1 - q_t)`, `q_t = e^{-4(1-t)}/3`.

**`cs_reduction_converse`** (proved, `Acceptance/Section5Converse.lean`; see below). The direction the paper also uses: a solution
`(V, Y², Z²)` of `csReduced` from `v_0` extends to a solution of (5.8) with `Y¹ = 0`, `Z¹ = 0` and
the given second halves. It is stated with `∃ X Y Z` rather than with the explicit positions
`x_0 + ∫_0^t V_s ds`: `ℳ²` asks `V` to be adapted and jointly measurable, not progressively
measurable, and the pathwise integral of such a `V` need not be `𝓕_t`-measurable as it stands;
the existential form leaves the choice of version to the proof. Not done: a lemma that in
`cs_linear_H2_not_H1` only the monotonicity item (H.1)(1) fails while the measurability,
Lipschitz and integrability items hold (the Lipschitz item for `β = 0` is the linear bound of
`csReduced`-type coefficients; not checked in Lean).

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
(5.1) and (5.8) have witnesses built from explicit solutions: for (5.1), `lq_solution_exists`
(the solution at `c_g = 2`, below) and `lq_eta_no_pole_hypotheses` (`c_g = -4`); for (5.8),
`cs_reduction_hypotheses` and `cs_3d_hypotheses` (above). `cs_Y1_zero` has none.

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

### The refutation of `lq_true_error` and the solution of (5.1) at `c_g = 2`

**The solution.** Instance: `x_0 = T = c_α = 1`, `σ = 0.7`, `c_x = 4`, `h̄ = 3`, `c_g = 2` (so
`c_g = c_α √(c_x/c_α)` and `η ≡ 2`, `lqEta_two`), on the complete space of
`exists_complete_setting`. The solution is explicit (`Examples5/LQSolution.lean`,
`lqSolution_solves`): `X = p + U`, `Y = q + 2U`, `Z = 2σ`, with `p_t = A e^t + B e^{-4t}`,
`q = -p'`, `A = 2/(2 + 3e^5)`, `B = 3e^5/(2 + 3e^5)` (`Examples5/LQExplicit.lean`), and
`U_t = σ W_t - 2σ e^{-2t} ∫_0^t e^{2r} W_r dr` built from the continuous version `contW` of `W`;
both equations of (5.1) hold pathwise for the continuous version, and the two Itô integrals, of
the constant integrands `σ` and `2σ`, are `σ W_t`, `2σ W_t` almost surely. `𝔼[U_t] = 0`
(Fubini), so the mean entering `ξ` is `q`, and `ξ = q - 2p` on `[0, 1]` (`lqXi_two`).

The counterexample does not depend on the identification of the filtration (READINGS rows 45,
59): it holds for every `BrownianSetting` (every `𝓕₀`); the integrands of both Itô integrals
are constants, whose integrals are `c W_t` for any filtration for which `W` is a Brownian
motion; `X`, `Y` are functionals of the path of `W` on `[0, t]` (modified on a null set), hence
adapted to the completion of `σ(W_s : s ≤ t)` as well as to `S.filtration`; and neither side of
(5.5) involves the filtration. The Lean filtration is in any case the paper's
(`Filtration/Blumenthal.lean`).

**`lq_true_error`, on a fixed family** (`MVFBSDE.Acceptance.lq_true_error_bounded_proper`,
`MVFBSDEContinuous/Acceptance/Section5RateBounded.lean`; deterministic lemmas in
`Examples5/LQEuler.lean`). The family is `K_N = 3` indicator functions on `[0, 2]`, all weights
of `ŷ` equal to `-5` and all weights of `ẑ` equal to `0` for every `N`. The three indicators of
`(-∞, x_min)`, `[x_min, x_max)`, `[x_max, ∞)` sum to one for every `x_min ≤ x_max`
(`sum_indicatorBasis_three`), so `ŷ_i ≡ -5`, `ẑ_i ≡ 0` on every such interval and do not depend
on `N` (the encoding indexes the weights by `N`, but they are the same numbers at every `N`);
the counterexample is proved for all such intervals at once
(`lq_true_error_counterexample_bounded_on`). Then `X̂_i = 1 + 5t_i + σ(W_{t_i} - W_0)` and
`X^MS_i = P_i + V_i` (`lqXMS_eq_add`), with `P = lqPE` the Euler scheme of the mean equation
`p' = -(2p + ξ)` and `V` the centred Euler scheme of `dU = -2U dt + σ dW` (`ouV`). The control
sums of the two sides are equal (`zsum_eq`, `zsum_eq_real`) and cancel. At `i < N` the left
side is at most `36 + 4 + 81 + 40 = 161` (`errAt_castSucc_le_five`, with `κ ≤ 1`,
`lqKappa_le_one`). At `i = N`: the left side is `5((p_1 - 6)² + 𝔼|U_1 - σW_1|²)` and
`𝔼|U_1 - σW_1|² ≤ σ²((1 - e^{-4})/4 + e^{-2})` (`meanSq_lqU_sub_W_le`: the Euler schemes
`V_M - σ(W_1 - W_0) = -2σ Q_M`, `Q` the Euler scheme of `J' = W - 2J`, converge pathwise to
`U_1 - σ(W_1 - W_0) = -2σ J_1` (`tendsto_ouEuler`, by uniform continuity on `[0, 1]`), and
Fatou's lemma bounds the limit's second moment by the limit `lim_M ouVar σ M` of theirs); the
right side is `5((P_N - 6)² + ouVar σ N)` exactly (`rhsAt_last_ge_five`; `integral_ouD_sq` from
the recursions of `𝔼V_k²` and `𝔼[V_k W_{t_k}]`, which use that increments are orthogonal to the
past). With `d_N = p_1 - P_N ≥ 3 B e^{-4}(1 - e^{-2})/N` (`lqPE_error_ge`: the local error of
the Euler step is at least `6 B e^{-4} τ²` for `τ ≤ 1/8`, by the third-order bound on
`e^{-4τ}`, and the lags add up with the factors `(1 - 2τ)^k`) and
`ouVar σ N ≥ σ²((1 - e^{-4})/4 + e^{-2}(1 - 4/N))` (`ouVar_ge`, from
`e^{-2}(1 - 4/N) ≤ (1 - 2/N)^N ≤ e^{-2}`), the right side at `t_N` exceeds the left by at least
`5(3 B e^{-4}(1 - e^{-2})(12 - 2p_1) - 4σ²e^{-2})/N ≥ 1/N` (`core_ineq`, with `p_1 ≤ 1/20`,
`B ≥ 0.995`, `e^{-2} ∈ [0.135, 0.14]`), and exceeds `161` by more than `1`. For every `C`,
`N = ⌈max(C, 0)⌉ + 8` violates `rhs ≤ lhs + C/N²`, in every Brownian setting of dimension one.

**Witnesses.** `lq_decouple_hypotheses`, `lq_mean_Y_hypotheses`, `lq_Z_hypotheses` and
`lq_true_error_relative_hypotheses` are all `lq_solution_exists`: the parameters above with
`c_g = 2 ≥ 0` and the explicit solution on a complete space (and `K_N = 3` for the last).

## The `c_g ≥ 0` restrictions: justification and scope (maintainer's note after review)

A blind reviewer judged `lq_decouple_nonneg_cg`, `lq_mean_Y_nonneg_cg` and `lq_Z_nonneg_cg`
"narrower", as a restriction must be: each is the printed claim plus `0 ≤ c_g`, and nothing else
differs (the mean formula reads the printed `C = C_x` as `c_x`). The condition is justified only
implicitly by the paper: Section 5.1 says (5.1) satisfies (H.1) with `α = c_g`, and (H.1) asks
`α ≥ 0`; the experiments use `c_g = 0.3`. It is not minimal: `η` stays defined for
`c_g ≥ −√(c_x c_α)` and `η̄` down to a further negative bound, so the corrections leave out a band
of negative `c_g` where the printed formulas still make sense (the reviewer's calculation, not
checked in Lean). The review report is kept under `audit/reviews/pending/` (a "narrower" verdict
cannot be promoted, MachineChecked #639).

## The range of `c_g`: where `η`, `η̄` have no pole

Write `r = √(c_x/c_α)`, `a = c_α r = √(c_α c_x)`, `ρ = √((h̄/(2c_α))² + c_x/c_α)`, `τ = T - t`.
The denominators of the printed `η` and `η̄` (`lqEtaDen`, `lqEtaBarDen`) are, in hyperbolic form
(`lqEtaDen_eq`, `lqEtaBarDen_eq`),

- `η`: `2 e^{rτ} (a cosh(rτ) + c_g sinh(rτ))`;
- `η̄`: `-(2/c_α) e^{ρτ} (c_α ρ cosh(ρτ) + (c_g - h̄/2) sinh(ρτ))`.

Both are affine in `e^{2rτ}` (resp. `e^{2ρτ}`), nonzero at `τ = 0`, so they vanish nowhere on
`[0, T]` exactly when they do not vanish at `t = 0` (`lqEta_noPole_iff`, `lqEtaBar_noPole_iff`):

- `η` has no pole on `[0, T]` iff `0 < a cosh(rT) + c_g sinh(rT)`, i.e. `c_g > -a coth(rT)`;
- `η̄` has no pole on `[0, T]` iff `0 < c_α ρ cosh(ρT) + (c_g - h̄/2) sinh(ρT)`, i.e.
  `c_g > h̄/2 - c_α ρ coth(ρT)`.

Horizon-free (`lqEta_noPole_forall_iff`, `lqEtaBar_noPole_forall_iff`): `η` has no pole for any
`T` iff `c_g ≥ -a`; `η̄` iff `c_g ≥ h̄/2 - c_α ρ = h̄/2 - √(h̄²/4 + c_α c_x)` (the smaller root of
`e² - h̄ e - c_α c_x`; closer to zero than `-a` since `h̄ > 0`). This confirms the reviewer's
calculation; for a fixed `T` the condition is strictly weaker (`coth > 1`).

**Where the earlier proofs used `0 ≤ c_g`.** Only through the nonvanishing of these denominators:
`lqEta_hasDerivAt`, `lqEtaBar_hasDerivAt` and the continuity lemmas (no sign of `η`, no bound on
a kernel used `0 ≤ c_g`). The decoupling, the control and the mean now take the nonvanishing on
`[0, T]` as their hypothesis (`lq_decouple_of_den`, `lq_Z_of_den`, `lq_mean_Y_of_den`); the
`c_g ≥ 0` versions are corollaries. The decoupling and the control need `η` only, the mean `η̄`
only.

**New clauses** (each the printed claim plus the condition, `corrects: as printed`, accepted):
`lq_decouple_eta_no_pole`, `lq_Z_eta_no_pole` (hypothesis on `η`), `lq_mean_Y_etabar_no_pole`
(hypothesis on `η̄`). The hypothesis is stated in the hyperbolic form above, a closed condition
on the parameters; `lqEta_noPole_iff` and `lqEtaBar_noPole_iff` show it says exactly that the
printed formula has no pole on `[0, T]`, so the formulas take no junk value under it. The `c_g ≥ 0`
clauses are kept. Witnesses: `lq_eta_no_pole_hypotheses` (`c_g = -4 < 0`: `x_0 = T = c_α = 1`,
`σ = 0.7`, `c_x = 16`, `h̄ = 6`, where `η ≡ -4`, the horizon-free boundary `c_g = -a`; solution
`lqnSolution_solves`, `Examples5/LQNegative.lean`, from the general constant-`η` solution
`lqgSolution_solves`, `Examples5/LQSolutionRate.lean`) and `lq_mean_Y_etabar_no_pole_hypotheses`
(the `c_g = 2` solution).

**The mean formula at negative `c_g`: an undefined representation.** `lq_mean_Y_neg_cg :
¬ PaperSpec.lq_mean_Y` refutes the Lean encoding, not the printed formula (no `refute` mark). At
the witness parameters above (`c_g = -4`), (5.1) has a solution, and `η̄` has a pole in `(0, 1)`
(`lq_neg_cg_etabar_pole`; explicitly at `t* = 1 - ln 6/10`). The means are
`p_t = A e^{2t} + B e^{-8t}`, `m_t = -2A e^{2t} + 8B e^{-8t}`, `B = 1/(1 - 6e^{-10})`,
`A = -6e^{-10}B`; so `𝔼[Y_1] = m_1 = 20Be^{-8} > 0`, while the encoded right side at `t = T` is
`x_0 η̄_T e^{…} = c_g e^{…} < 0` for every real value of the exponent. The integral `∫_0^1 η̄`
diverges, so the printed formula has no value there; the encoding totalises it. The finding is
that the paper's representation of the mean is not well-defined for some parameters that admit a
solution (the mean of `X` crosses zero while that of `Y` stays finite, so the ratio develops a
pole), outside the implicit restriction `c_g ≥ 0` of (H.1). The solution lies on the complete
space of `exists_complete_setting`, built from the continuous version of `W` and constant
integrands. Generally (argued, not in Lean): when `η` has no pole and `η̄` has one at
`t* ∈ (0, T)`, `p` changes sign at `t*` and the printed formula is undefined for `t ∈ [t*, T]`
(it holds on `[0, t*)`).

**The definedness clause `lq_mean_Y_defined`** (clause "as printed, with its definedness";
`MVFBSDEContinuous/PaperSpec/Section5.lean`). What the paper prints: for all `t ∈ [0, T]`,
`𝔼[Y_t]` "can be expressed as" `x_0 η̄_t exp(-(1/c_α) ∫_0^t η̄)`, with no condition on `c_g`. The
proposition: for every solution of (5.1) and every `t ∈ [0, T]`, (i) the denominator of `η̄_t`
(`lqEtaBarDen`, the printed one) is nonzero, (ii) `η̄` is integrable on `[0, t]`
(`IntervalIntegrable`, the Lebesgue integral), and (iii) the formula holds. Choices:

- *Conjunction, not conditional.* "The formula holds for all `t`" is read as "the expression has a
  value at every `t` and that value is `𝔼[Y_t]`". The conditional reading (for every `t` where
  the expression is defined, it equals `𝔼[Y_t]`) adds a hypothesis the paper does not print and
  would let the claim hold where its expression has no value. It is not stated.
- *Two definedness obligations*, one for each operation that can fail: the division at `t` and
  the integral over `[0, t]`. Lean's `x / 0 = 0` and its Bochner value `0` for a non-integrable
  function are then never used to decide the claim. A zero of the denominator at `t > 0` is
  always a genuine pole (numerator and denominator are affine in `E` and vanish together only
  if `η̄` is a constant solution of its Riccati equation, `c_g = c_α δ^±`, whose denominator has
  no zero), so (i) adds to (ii) only at `t = 0`.
- *Lebesgue integrability.* An improper integral could in principle exist where the Lebesgue one
  does not; at the counterexample it does not either (`tendsto_integral_lqnEtaBar`). A principal
  value is neither printed nor used.

**Its refutation** (`lq_mean_Y_defined_neg_cg : ¬ PaperSpec.lq_mean_Y_defined`, refute mark,
`Acceptance/Section5Poles.lean`), at the solution `lqnSolution_solves` (`x_0 = T = c_α = 1`,
`σ = 0.7`, `c_x = 16`, `h̄ = 6`, `c_g = -4`; complete space of `exists_complete_setting`), at
`t = T`, by (ii) alone: there `η̄_t = (16E + 24)/(2E - 12)`, `E = e^{10(1-t)}`
(`lqnEtaBarNum_eq`, `lqnEtaBarDen_eq`, `Examples5/LQEtaBarPole.lean`), so

- `lqnEtaBar_pole`: `t* = 1 - (log 6)/10 ∈ (0, 1)`, the denominator vanishes at `t*` and only
  there, the numerator is `120` there, and `|η̄_t| → ∞` as `t → t*`: a non-removable pole;
- `not_intervalIntegrable_lqnEtaBar`: `η̄` is not integrable on `[0, t]` for every `t ≥ t*`
  (`(t - t*)⁻¹ = O(η̄)` near `t*`, Mathlib's `not_intervalIntegrable_of_sub_inv_isBigO_punctured`);
- `tendsto_integral_lqnEtaBar`: `∫_0^s η̄ = -2s - log(E_s - 6) + log(e^{10} - 6) → +∞` as `s ↑ t*`.

The denominator at `t = T` is `-10 ≠ 0`, so the refutation rests on no junk value. Witness:
`lq_mean_Y_defined_hypotheses` (the same solution, `c_g < 0`). This refutes the unrestricted
printed claim; it is the clause the refute mark belongs to under the project's standard (a
refutation in the paper's class at an admissible solution, not resting on Lean's values for an
undefined expression). The totalised `lq_mean_Y` keeps no mark and is no longer a clause of the
claim: it measures Lean's value for an integral that does not exist, not anything the paper
says. The restricted clauses (`c_g ≥ 0`, no pole of `η̄`) are recorded as corrections of the
definedness clause.

**What it does not refute.** Before the pole the formula holds at this solution
(`lqnEtaBar_formula_lt_pole`: `x_0 η̄_t exp(-∫_0^t η̄) = m_t` for `t ∈ [0, t*)`), so the failure
is one of definedness, not of value. For `c_g ≥ 0`, and under the no-pole condition, the
expression is defined at every `t ∈ [0, T]` (`lqEtaBar_defined_of_nonneg_cg`,
`lqEtaBar_defined_of_noPole`), so the accepted clauses `lq_mean_Y_nonneg_cg` and
`lq_mean_Y_etabar_no_pole` are free of junk and stand. Whether the paper's claim carries the
restriction `c_g ≥ 0` is a reading: (5.1) prints `x_0, T, c_α, σ, c_x, h̄ > 0` and nothing on
`c_g`, while the (H.1) constant `α = c_g` suggests `c_g ≥ 0` (indeed `c_g > 0`, FINDINGS item 4).
On the literal reading the claim is refuted; on the restricted reading the counterexample lies
outside it and the claim is proved.

**The printed decoupling and control, outside the range** (in Lean: last section). If `η` has a
pole at `t* ∈ [0, T)` (always simple, since numerator and denominator of the Möbius form do not
vanish together), then for every solution the decoupling holds on `(t*, T]` (the proof uses `η`
only on `[t, T]`), and the argument of `lq_Z_of_den` on `[t, T]`, `t > t*`, would give `Z = ση`
a.e. there; `∫_{t*}^T η² = ∞` then contradicts `Z ∈ ℳ²` because `σ > 0`. So (5.1) has no solution
of the paper's class, and the printed `lq_decouple`, `lq_Z` hold vacuously there: they are true
as printed for every real `c_g` on this argument, and cannot be refuted. The no-pole clauses are
therefore not corrections of a false claim but restrictions of a true one. Where `η` has a pole,
`lq_mean_Y` holds
vacuously by the same argument; it fails where `η` has none and `η̄` has one in `(0, T)`, in the
sense above (the formula is undefined there; in general argued, at `c_g = -4` in Lean:
`lq_mean_Y_defined_neg_cg`). If `η̄` vanishes at `t = 0`
exactly, the mean problem has no solution (`x_0 > 0`), so again none of (5.1).

Status words: `machinechecked check` is the record; the reviewers are AI models of the author's
family, so any "accepted" is not a human review.

**Maintainer's note on the clause kinds.** For the decoupling field and `Z = ση` the printed
clauses are true for every `c_g` (where `η` has a pole in `[0, T)`, `Z = ση` would not be
square integrable, so (5.1) has no solution and the claims hold vacuously; last section). Their
`c_g ≥ 0` and no-pole clauses are therefore restrictions of claims believed true, not
corrections, and carry no `corrects` mark; they are named "restricted to …". For the mean of `Y`,
see the note below: its printed formula is undefined, not false, beyond the pole.

**Maintainer's note on `lq_mean_Y_neg_cg` (after a second reading).** The Lean theorem refutes
the Lean statement: at `c_g = -4` (`x₀ = T = c_α = 1`, `σ = 0.7`, `c_x = 16`, `h̄ = 6`) an explicit
solution of (5.1) exists (`lqnSolution_solves`) with `𝔼 Y₁ > 0`, while the printed formula at
`t = T` is `x₀ c_g exp(−c_α⁻¹ ∫₀¹ η̄) < 0` for every real value of the integral. But at these
parameters `η̄` has a pole in `(0, 1)` and the integral diverges, so the printed formula has no
value there: the finding is that **the displayed representation of the mean is not well-defined
for some parameters that admit a solution** (the mean of `X` crosses zero while the mean of `Y`
stays finite, and the ratio representation develops a pole), not that a well-defined equality
gives the wrong value. The parameter `c_g < 0` is also outside the paper's implicit restriction
through (H.1) (`α = c_g ≥ 0`). The clause therefore carries no `refute` mark; its `c_g ≥ 0` and
no-pole clauses are named "restricted to …" without `corrects`, as for the decoupling field.

**After review of the no-pole clauses.** A blind reviewer (AI, of the author's family) judged
all three "narrower": each is exactly the printed claim plus the no-pole hypothesis, which is
exactly the condition under which the printed formula is defined on `[0, T]`; the report is kept
under `audit/reviews/pending/` (narrower cannot be promoted, MachineChecked #639). The reviewer
noted it had not checked non-vacuity; the witness `lq_eta_no_pole_hypotheses` does include a
solution of (5.1) on a complete space at `c_g = -4` (`lqnSolution_solves`), so the hypotheses,
the solution notion included, hold together.

## The printed decoupling and control, for every `c_g`

`lq_decouple : PaperSpec.lq_decouple` and `lq_Z : PaperSpec.lq_Z`
(`MVFBSDEContinuous/Acceptance/Section5Poles.lean`; axioms `propext`, `Classical.choice`,
`Quot.sound`; not reviewed) are the printed clauses, every real `c_g`. The proof splits on the
pole condition `0 < a cosh(rT) + c_g sinh(rT)` (`r = √(c_x/c_α)`, `a = c_α r`): where it holds,
the no-pole theorems; where it fails, (5.1) has no solution (`lq_not_solves_of_pole`,
`Examples5/LQPole.lean`), so the claims hold vacuously. The argument formalised:

- **The pole** (`lqEta_pole`). The denominator `D(t) = a - c_g + (a + c_g) e^{2r(T-t)}` has
  `D(T) = 2a > 0` and `D(0) ≤ 0` (the condition fails, `lqEtaDen_eq`), so `a + c_g < 0` and, by
  the intermediate value theorem, `D(t*) = 0` for some `t* ∈ [0, T)`. The boundary case
  `a cosh(rT) + c_g sinh(rT) = 0` is the pole `t* = 0`, included; a pole at `T` is impossible
  (`D(T) = 2a`). On `(t*, T]`, `0 < D(t) ≤ Λ (t - t*)` with `Λ = -(a + c_g) e^{2r(T-t*)} 2r`, and the
  numerator is at least `2a`, so `η_t² ≥ κ/(t - t*)²`, `κ = (2a²/Λ)²`.
- **Step 1: `Z = ση` on each `[t₁, T]`, `t₁ > t*`** (`lq_Z_eq_of_den_Icc`). The decoupling at
  `t` needs `η` only on `[t, T]` (`lq_decouple_of_den_Icc`), and `lq_regular`,
  `lq_increment_bound` take a left end `t₀ ≥ 0` with `η` pole-free on `[t₀, T]` (the old
  statements are `t₀ = 0`). The identification `ItoStep.ae_eq_of_increment_bound_Icc` gives
  `Z = σ η` a.e. on `[t₁, T] × Ω` for `t₀ < t₁`: on the grid `π_N` of `[0, T]` with
  `τ_N ≤ t₁ - t₀`, the cells starting at or after `t₀` cover `[t₁, T]` and get the weights
  `σ η(t_{j+1})`; the earlier cells get weight `0`, and there both sides of the Euler bound are
  equal by the Itô isometry for an increment (`ItoStep.lintegral_sq_itoIntegral_sub`), so they
  cancel.
- **Step 2: over a sequence `t₁ ↓ t*`** (`lq_Z_eq_of_den_Ioc`). With
  `t_n = t* + (T - t*)/(n + 2)`, `(t*, T] = ⋃_n [t_n, T]`, so for almost every `ω`,
  `Z_r(ω) = σ η_r` for almost every `r ∈ (t*, T]`.
- **Step 3: `∫_{(t*, T]} η² = ∞`** (`lintegral_lqEta_sq_eq_top`), from `η² ≥ κ/(t - t*)²`: the
  integral over `[t* + ε, t* + 2ε]` is at least `κ/(4ε)`.
- **Step 4: the contradiction** (`lq_not_solves_of_pole`). For almost every `ω`,
  `∫_0^T |Z_r(ω)|² dr ≥ σ² ∫_{(t*, T]} η² = ∞` (`σ > 0`, `|Z^{00}| ≤ ‖Z‖`), so
  `𝔼 ∫_0^T |Z|² = ∞`, against `IsItoIntegrand.sq_integrable`.

So the printed decoupling and control are true for every `c_g` in Lean's reading of (5.1)
(`SolvesMVFBSDE`, `Z ∈ ℳ²`); the junk value of `η` at the pole plays no role, since no solution
exists there. The clause names are unchanged: the `c_g ≥ 0` and no-pole clauses are restrictions
of the printed clause, now itself accepted. The reviewers are AI models of the author's family;
"accepted" is not a human review.

**Inventory after the printed proofs.** With the printed decoupling field and `Z = ση` proved for
every `c_g` (`Examples5/LQPole.lean`), their "restricted to `c_g ≥ 0`" and "restricted to `η` has no
pole" clauses are implied by the printed ones and are removed from `audit/claims.json`; the
propositions and theorems stay in Lean (`lq_decouple_nonneg_cg`, `lq_decouple_eta_no_pole`,
`lq_Z_nonneg_cg`, `lq_Z_eta_no_pole`), as lemmas on the route. The mean of `Y` keeps its clauses.

### Proof of `cs_reduction_converse` (`MVFBSDEContinuous/Acceptance/Section5Converse.lean`)

The witness of the existential: `X_t = (x_0 + ∫_0^t V_s ds, V_t)` (the integrand extended by zero
outside `[0, T]`, so the formula is defined for every `t`), `Y = (0, Y²)`, `Z` with upper block
`0` and lower block `Z²`; the second halves are the given processes at every `(t, ω)`, as the
statement asks. The steps:

- *Adaptedness of the positions.* `∫_0^t V_s ds` is measurable in `ω` (Fubini on the jointly
  measurable extension) and almost surely equal to its conditional expectation given `𝓕_t`
  (`ae_eq_condExp_setIntegral`, coordinatewise, using only that each `V_s`, `s ≤ t`, is
  `𝓕_t`-measurable and `V ∈ L²(Ω × [0, t])`); the filtration of the Brownian setting contains
  every measurable null set (it is augmented), so a measurable function a.s. equal to an
  `𝓕_t`-measurable one is `𝓕_t`-measurable (`BrownianSetting.stronglyMeasurable_of_ae_eq`). This
  is the version question the account above raised; the explicit positions serve.
- *`ℳ²`.* `|x_0 + ∫_0^t V|² ≤ 2|x_0|² + 2T ∫_0^T |V|²` (Cauchy–Schwarz on `[0, T]`).
- *Equations by halves.* For `β = 0` the first half of the drift is the velocity, the first half
  of the driver and of `g` vanish (`csGenerator_f_castAdd`, `csGenerator_g_castAdd`), and the
  second halves of drift, driver and `g` are those of `csReduced` once the laws are evaluated
  (`integral_law_tripleProcess`; the drift where `V_s` is integrable, for almost every `s`); the
  first half of each Itô integral is the integral of the zero upper block, zero almost surely
  (`fstHalf_itoIntegral`, `itoIntegral_ae_zero`), and the second half is the integral of the lower
  block (`sndHalf_itoIntegral`).

Classification of the printed argument: the paper asserts the reduction (l. 4006–4013) and uses
it in both directions without argument; the converse is a routine verification (routine
justification omitted), with one measure-theoretic point (the adaptedness of `∫_0^t V`), settled
by the augmentation of the filtration. No hypothesis was added; the statement is unchanged.

