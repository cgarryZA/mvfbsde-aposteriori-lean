## Section 3 (`MVFBSDE/PaperSpec/Section3.lean`): the author's account

Written by the statement author, for reviewers to read after their verdict. It is not a review.
Line numbers are those of the arXiv v3 source. All restatements are mine.

### Choices common to every proposition

- **Setting.** Each proposition quantifies, inside itself, the dimensions `n, m, d`, the time
  `T`, the probability space `(Ω, m0, P)` with `P` a probability measure, a filtration
  `𝓕 : Filtration ℝ m0`, the initial value `ξ₀` and the generator. The definitions it uses are
  those of `MVFBSDE/Basic.lean` … `Estimator.lean`, with their readings in `audit/READINGS.md`
  (grid processes, grid martingales, the driver given on the grid after `N`, `ℝ≥0∞`-valued
  second moments).
- **Positive dimensions.** (H.1) begins "Let `n, m, d ∈ ℕ`", and the paper's `ℕ` starts at `1`
  (as for `N`). Every proposition therefore assumes `0 < n`, `0 < m`, `0 < d`. This is printed,
  it only narrows the claims, and it is not used by either proof.
- **`N ≥ 1`, `T > 0`** in every proposition, as the paper's `N ∈ ℕ` and (H.1) say.
- **The driver** `W` is quantified after `N`, with `IsDrivingMartingale` (DESIGN 6): the
  constants must serve every driver.
- **"A solution" / "the solution".** Theorems 3.1 and 3.2 compare `û` with a solution `u` of
  (2.1). Both are stated for every solution `u` (`IsSolution`, which includes `u ∈ 𝒮_N`).
  Theorem 3.2's "the" presupposes uniqueness (Theorem 2.5); stating it for every solution is
  what its proof gives and does not need Theorem 2.5. When no solution exists the conclusion is
  vacuous, which is also what the printed statement says.
- **Inequalities in `[0, ∞]`.** `estimator` and `errorSq` are `ℝ≥0∞`. Efficiency is
  `estimator / ofReal C ≤ errorSq`, reliability `errorSq ≤ ofReal C * estimator`, with `C > 0`
  real. MachineChecked's `totalised` warning on the division: the divisor `ofReal C` is neither
  `0` (as `C > 0`) nor `∞`, so the junk cases `x / 0` and `∞ / ∞` cannot occur; the remaining
  case `∞ / c = ∞` says that an infinite estimator forces an infinite error, which is what the
  printed inequality means in `[0, ∞]`.
- **Adaptedness.** (H.1) does not say the coefficients are adapted (FINDINGS 1). Every claim
  whose proof needs it has a proposition as printed (false; its refutations are listed below)
  and one with `Generator.IsAdapted` added (`_adapted`, the inventory's `corrects`). The two
  propositions
  that are proved need no adaptedness and have one clause.

### Theorem 3.1 (`error_efficient_discrete_exp`, `error_efficient_discrete_exp_adapted`)

**What the paper prints** (lines 1645–1685). Under (H.1)(2) there is `C > 0`, depending only on
`T` and `L`, such that for every `N` and every `û ∈ 𝒮_N` the squared error of `û` against a
solution of (2.1) on `π_N` is at least `ℰ_π(û)/C`.

**What the propositions say.** For `T > 0` and `L` there is `C > 0` such that for all positive
dimensions, every probability space and filtration, every `ξ₀` and every generator that is
measurable (`Generator.IsMeasurable`) and Lipschitz with constant `L` (`LipschitzH1`; the
corrected one also `IsAdapted`), every `N ≥ 1`, every driver, every `û ∈ 𝒮_N` and every
solution `u`: `estimator û / ofReal C ≤ errorSq û u`.

**Choices.**
- `C` is chosen after `T` and `L` and before everything else: the statement itself says it
  depends only on `T` and `L` (decision of the plan). This forbids dependence on the dimensions,
  `ξ₀`, the space, `N` and the driver, which the statement's "only" excludes.
- *Measurability.* The theorem assumes "(H.1)(2)". The coefficients of (H.1) are introduced in
  its preamble as measurable functions, so I read the preamble as part of every item and keep
  `IsMeasurable`. This only narrows the claim. Items (1) and (3) are not assumed, so `ξ₀` is any
  function; a solution forces `X_0 = ξ₀` a.s.
- The sentence "the theorem holds for any time grid as long as a solution exists" (lines
  1638–1640) is scoped `part-of` this theorem: on uniform grids it is the theorem, and the paper
  never defines a non-uniform grid.

### Theorem 3.2 (`error_reliable_discrete_exp`, `error_reliable_discrete_exp_adapted`)

**What the paper prints** (lines 2095–2134). Under (H.1) there is `C > 0` such that for all
sufficiently large `N` and every `û ∈ 𝒮_N`, the squared error against the solution is at most
`C ℰ_π(û)`.

**What the propositions say.** For positive dimensions, `T > 0`, every space, filtration, `ξ₀`,
generator and constants `G, α, β₁, β₂, L` with `AssumptionH1` (and `IsAdapted` in the corrected
one), there are `C > 0` and `N₀` such that for every `N ≥ max(N₀, 1)`, every driver, every
`û ∈ 𝒮_N` and every solution `u`: `errorSq û u ≤ ofReal C * estimator û`.

**Choices.** Printed order: the space and generator first, then `C`, then `N₀` ("∃ C … for all
sufficiently large N"), then the rest. Quantifying the constants of (H.1) universally before the
hypothesis is equivalent to "(H.1) holds for some constants". `C` and `N₀` may depend on the
generator, the space and `ξ₀`; the stronger uniform claim is Remark 3.1's.

### Remark 3.1, Remark 3.3 of the journal version (`constant_dependence`, `_adapted`)

**What the paper prints** (lines 2137–2151). The constant `C` of Theorem 3.2 depends on `T`,
`α`, `β₁`, `β₂`, `L`, the spectral norm of `G`, that of `(G^*G)^{-1}G^*` if `m ≥ n` and that of
`(GG^*)^{-1}G` if `n ≥ m`; in particular not explicitly on `m, n, d`.

**What the propositions say.** For `T > 0` and reals `α, β₁, β₂, L, κ, κ₁, κ₂` there is `C > 0`
such that for all positive dimensions and every `G` with `specNorm G = κ`, with
`specNorm ((GᵀG)⁻¹Gᵀ) = κ₁` if `n ≤ m` and `specNorm ((GGᵀ)⁻¹G) = κ₂` if `m ≤ n`, every space,
filtration, `ξ₀` and generator satisfying `AssumptionH1` with these constants (and `IsAdapted`),
there is `N₀` such that Theorem 3.2's bound holds for all `N ≥ max(N₀, 1)`.

**Choices.**
- "Depends on the listed quantities" is read as: `C` is a function of their values. The values
  are fixed first, `C` is chosen, and then everything with those values is quantified (uniform
  order, DESIGN 15). Equalities `specNorm … = κ` encode "a function of the norm", not a bound.
  The conditional norms are hypotheses under `n ≤ m` and `m ≤ n`, so a norm the remark does not
  list for the case at hand does not constrain `C`.
- The remark says nothing about `N₀`; `N₀` is chosen after the generator (decision of the plan),
  the weakest reading.
- `specNorm` (new, `MVFBSDE/SpectralNorm.lean`) is the operator norm of
  `Matrix.toEuclideanLin A`, which is the spectral norm (largest singular value).
- *Matrix inverse* (MachineChecked's `totalised` warning on `⁻¹`): Lean's matrix inverse is `0`
  for a singular matrix. Under `n ≤ m` a full-rank `G` (rank `n`) has `GᵀG` invertible, and
  under `m ≤ n` `GGᵀ` is invertible; full rank is part of `AssumptionH1`. For a `G` that is not
  of full rank the norm hypothesis may read the junk value, but then `AssumptionH1` fails and the
  proposition asserts nothing about that `G`. So the junk value never decides the claim.
- `(GG^*)^{-1}G` is as printed (the right inverse would be `G^*(GG^*)^{-1}`, its transpose,
  which has the same spectral norm).
- The remark's further sentence about the constants of Section 4 belongs to those statements.

### The equivalence sentence (`estimator_equivalent_to_error`, `_adapted`)

**What the paper prints** (lines 1631–1633). As efficient and reliable, the estimator is
equivalent to the squared `L²` error between `û` and the solution.

**What the propositions say.** As printed: under (H.1) there are `C > 0` and `N₀` such that
for every `N ≥ N₀`, every driver, `û ∈ 𝒮_N` and solution `u`, both `estimator/C ≤ errorSq` and
`errorSq ≤ C · estimator`. With adapted coefficients: the same with `IsAdapted`, and nothing
else.

**Choices.** The sentence names no grid size. It opens with "Hence" after the definitions of
efficiency and reliability and summarises Theorems 3.1 and 3.2; the second holds only for
sufficiently large `N`, so the weakest reasonable reading of the summary carries that threshold
(READINGS row 41). An earlier version read it for every `N ≥ 1`, which claims more than both
theorems; a refutation of that reading at a coarse grid would have refuted a statement the paper
does not make (a reviewer's point, accepted). The printed clause is false for want of
adaptedness (FINDINGS 1), refuted in the formal class only
(`Acceptance.estimator_equivalent_to_error`, no `refute` mark); the adapted clause differs from it
by `IsAdapted` alone. One
`C` serves both directions (the maximum of the two theorems' constants).

### The auxiliary processes lie in `𝒮_N` (`auxiliary_inSN`, `_adapted`)

**What the paper prints** (lines 2048–2057). Under (H.1), for `û ∈ 𝒮_N`, the processes
`(X̄, Ȳ, Z̄, M̄)` defined by the recursion `eq:Theta_bar_exp` (line 2058) are in `𝒮_N` ("we introduce the processes …
in `𝒮_N`").

**What the propositions say.** Under `AssumptionH1` (and `IsAdapted`), for `N ≥ 1`, every
driver and every `û ∈ 𝒮_N`, `InSN (Tuple.auxiliary û)`.

**Choices.** The membership is asserted, not proved, in the text; it is a claim. As printed it
is false (a coefficient that looks at the future makes `X̄_{i+1}` non-adapted). With
adaptedness, measurability follows from the joint measurability of the coefficients composed
with `Θ̂_i`, square integrability from the Lipschitz bound and (H.1)(3), and the stochastic terms
from the conditional covariance of the driver.

### The estimator through the auxiliary processes (`error_law_Theta_bar_bwd_imp`, proved)

**What the paper prints** (lines 2071–2088). Under (H.1), for `û ∈ 𝒮_N`, `ℰ_π(û)` equals the
sum of its first two terms and of `max_{i<N} 𝔼|X̂_{i+1} - X̄_{i+1}|²` and
`max_{i<N} 𝔼|Ŷ_{i+1} - Ȳ_{i+1}|²`.

**What the proposition says.** Exactly that, with every hypothesis of the passage ((H.1), `N ≥ 1`,
a driver, `û ∈ 𝒮_N`), as an equality in `[0, ∞]`.

**Choices.** The last term is printed without the expectation sign (typo, FINDINGS
"Typographical"); read with it. The identity holds pointwise for the `X` terms. For the `Y`
terms the estimator subtracts `M̂_{i+1}` while `Ȳ_{i+1}` contains `M̂_{i+1} - M̂_0`, so the two
integrands differ by `M̂_0`: they agree almost surely because `M̂_0 = 0` in `𝒮_N`. That is the
only hypothesis the proof uses; (H.1), the driver and the rest of `𝒮_N` are kept as printed.

### Reduction to the Introduction's estimator (`estimator_reduces_to_intro`, proved)

**What the paper prints** (lines 1578–1584). The estimator (3.1) reduces to (1.2) for an
approximation `(X̂, Ŷ, Ẑ) ∈ 𝒮_N^0` (with `M̂ ≡ 0`).

**What the proposition says.** For `N ≥ 1`, every driver and every triple `(X, Y, Z)` with
`(X, Y, Z, 0) ∈ 𝒮_N^0`, `estimator (X, Y, Z, 0) = introEstimator (t_k)_k ξ₀ gen W X Y Z` on the
uniform grid `t_k = k τ_N`.

**Choices.**
- `introEstimator` (new, `MVFBSDE/IntroEstimator.lean`) is (1.2) on a grid `t_0, …, t_N` given as
  real numbers, with `Δ_j = t_{j+1} - t_j`, the driver by its grid values and the coefficients of
  a `Generator`. The Introduction's coefficients are those of the continuous equation (1.1) and
  its driver a Brownian motion; on the grid only these values enter, and a deterministic
  coefficient is a `Generator` that ignores `ω`. The Introduction's grid is increasing from `0` to
  `T`; the definition does not ask it, and the claim uses only the uniform grid.
- (H.1) is not assumed: the sentence is about the definitions only.
- The identity holds for every triple; the hypotheses on `W` and on `𝒮_N^0` are kept as the
  passage's setting.

### What a witness must meet (left out: the concrete setting is built elsewhere)

All: `n, m, d ≥ 1`, `T > 0`, a probability space with a filtration, `N ≥ 1` and a driver with
`IsDrivingMartingale` (coin walk), `û ∈ 𝒮_N` not almost surely zero.

- Theorem 3.1: a generator with `IsMeasurable` and `LipschitzH1 L` (and `IsAdapted`), and a
  solution `u` of (2.1) with `IsSolution` (for example `b = f = 0`, `σ = I`, `g(x) = x` in
  dimension one: `X = Y = ξ₀ + W - W_0`, `Z = 1`, `M = 0`).
- Theorem 3.2, Remark 3.1, the equivalence: `AssumptionH1` with constants (and `IsAdapted`) and a
  solution `u` (the linear generator with `ξ₀ = 0` has the zero solution); Remark 3.1 also a `G`
  with the three norm hypotheses (`G = I`: all norms `1`).
- `auxiliary_inSN`, `error_law_Theta_bar_bwd_imp`: `AssumptionH1` (and `IsAdapted`), `û ∈ 𝒮_N`.
- `estimator_reduces_to_intro`: a triple with `(X, Y, Z, 0) ∈ 𝒮_N`.

### Theorem 3.1: the proof and the refutation (author's account)

**With adapted coefficients** (`Acceptance.error_efficient_discrete_exp_adapted`). The constant
is `efficiencyConstant T L`, a function of `T` and `L` only (`MVFBSDE/Efficiency.lean`). The
proof follows the paper's: each term of the estimator is written, almost surely, through the
differences `δX, δY, δZ, δM` and the differences of the coefficients (the solution's equations
summed over the grid, and `M_0 = 0`); squares of sums are split with
`|a + b|² ≤ 2|a|² + 2|b|²`; the drift sums by Cauchy–Schwarz with `(i + 1) τ_N ≤ T`; the
stochastic sums `∑ H_j ΔW_j` by the discrete isometry `𝔼|∑_{j ≤ i} H_j ΔW_j|² =
τ_N ∑_{j ≤ i} 𝔼|H_j|²` (`MVFBSDE/CondExp.lean`), which needs `H_j` measurable for `𝓕_{t_j}`:
this is where adaptedness of `σ` enters (for `Z`, membership in `𝒮_N`); the martingale term by
`𝔼|δM_{i+1}|² ≤ 𝔼|δM_N|²`; the coefficients by (H.1)(2) and the coupling bound
`𝒲₂(ℙ_{Θ̂}, ℙ_Θ)² ≤ 𝔼|Θ̂ − Θ|²`. Unlike the paper, the cross term between `∑ δZ_j ΔW_j` and
`δM_{i+1}` is not shown to vanish; it is absorbed by the factor 2, which changes only the
constant. The proof does not use `IsMeasurable` (adaptedness implies it) nor `M̂_0 = 0`. All
second moments are in `[0, ∞]`; no integrability of the coefficients at `û` is assumed beyond
what (H.1)(2) and `𝒮_N` give.

**As printed** (`Acceptance.error_efficient_discrete_exp`, a proof of the negation). With
`T = L = 1` and any `C`, take `N = ⌈C⌉ + 1`, dimensions `1`, the coin space and the coin walk,
`ξ₀ = 0` and `peekGenerator` (`MVFBSDE/Examples/FutureCoin.lean`): `b = f = g = 0`,
`σ(ω, t, θ, μ) = x · coinSign t ω`. It is measurable and Lipschitz with constant `1`, and at
`t_i` it reads the coin that drives `ΔW_i`. The zero tuple solves (2.1); the constant tuple
`X̂ = 1` (and `Ŷ = Ẑ = M̂ = 0`) has error `1` and estimator at least `N > C` (its forward term
at the last index is `N² τ_N = N`), so `ℰ/C ≤ Err` fails. The generator, the space, `ξ₀` and
the dimensions do not depend on `N`, so the negation also refutes every weaker reading in which
`C` may depend on them; only the driver depends on `N`, as DESIGN 6 and the paper's "for each
`N` … a given (possibly piecewise-constant) martingale" (lines 844–870) allow. A reading with
one driver for all `N` (a Brownian motion) is not refuted in Lean; a sketch:
`σ = x · sgn(W_{t + 2^{-ℓ(t)}T} − W_t)` at dyadic `t` of level
`ℓ(t)`, `N = 2^k`, gives a forward term of order `N T`.

**As printed, in the paper's class** (`Acceptance.error_efficient_discrete_exp_admissible`, the
negation the inventory's `refute` names). The coin space above has a coin at every real index
and the filtration of the coins of index `< t`, which is not right-continuous; the propositions
do not ask completeness, right-continuity or joint measurability (READINGS rows 1, 12), so that
negation refutes the encoding, not yet the paper. The second one does not have this gap. With
`T = L = 1`, any `C` and `N = ⌈C⌉ + 1`, the space is `Fin N → Bool` with all subsets measurable
and the uniform law (complete); the filtration is generated by the coins `j` with
`t_{j+1} ≤ t` (coin `j` revealed at the right end of its interval): it is right-continuous and
contains every null set (only `∅`). The walk `W_k = √τ_N ∑_{j<k} ε_j` is a driving martingale.
The generator has `b = f = g = 0` and `σ = x · ε_{j(t)}`, `j(t) = ⌊N t⌋` the interval of `t`
(`σ = 0` for `t ≥ 1`, coin `0` for `t < 0`): it is measurable jointly in `(ω, t, θ, μ)`,
satisfies (H.1)(2) with `L = 1`, vanishes at the state `0` (so the coefficient part of (H.1)(3)
holds), and is not adapted (at `t_0` it reads coin `0`, and `𝓕_0` is trivial). The same tuples
as above give estimator `≥ N > C` and error `≤ 1`. These facts are one Lean theorem,
`error_efficient_discrete_exp_admissible_setting`.

What it meets, in my reading: every hypothesis that printed Theorem 3.1 states, namely
(H.1)(2) and the measurability of (H.1)'s preamble, on a space and filtration of the paper's
notation. It is **not** shown to meet all of (H.1): the monotonicity (H.1)(1) is neither
proved nor refuted for it ((H.1)(3) holds, as `ξ₀ = 0` and the coefficients vanish at the
state `0`). Theorem 3.1 does not assume (H.1)(1), so this does not weaken the refutation of the
printed statement; it does mean the example says nothing about a reading of Theorem 3.1 under
all of (H.1). Everything the printed statement fixes before the constant, namely `T` and
`L`, is fixed in the counterexample (`T = L = 1`); the space, the dimensions, `ξ₀`, the
generator and `N` all come after `C`, so a finite space chosen with `N` is enough. The space
depends on `N`; a statement that fixed the space before `N` would need another example
(`PLAN.md`, "What is left", item 7).
The reviewers are AI models of the author's family; nothing here is a human review.

### Theorem 3.2, Remark 3.1 and the equivalence: refutations in the paper's class (author's account)

`error_reliable_discrete_exp`, `constant_dependence` (its clause "as printed") and
`estimator_equivalent_to_error` carry `refute` marks naming
`Acceptance.error_reliable_discrete_exp_admissible`, `constant_dependence_admissible` and
`estimator_equivalent_to_error_admissible` (`MVFBSDEContinuous/Acceptance/PrintedRefutations.lean`).
Each statement fixes the space, the filtration and the generator before `N₀` (Remark 3.1 also
before `C`'s threshold), so one setting serves every `N`: the completed Wiener space with the
augmented Brownian filtration, as in the account of Section 2. The generator `futureGrowth`
(`b = 0`, `σ = −z + c(ω, t) x`, `f = x`, `g = x`) satisfies all of (H.1) with `G = I_1`, `α = 1`,
`β₁ = 0`, `β₂ = 3/4`, `L = 2`, is measurable jointly in `(ω, t, θ, μ)` and is not adapted; `c`
reads at `t = j/p` (`p` prime, `0 < j < p`) the sign of `B_{(j+1)/p} − B_{j/p}`. With the walk of
these signs as driving martingale on `π_p`, `σ ΔW_i = −z ΔW_i + √τ_p x` for `i ≥ 1`, the
deterministic `shiftTuple p` (`X_i = (1 + √τ_p)^{i−1}`) solves (2.1) with initial value `1`, the
zero tuple (in `𝒮_p`) has estimator `1`, and its squared error against `shiftTuple p` is at least
`p − 2`. Primes are unbounded, so no `C` and `N₀` serve; for Remark 3.1 the constants of (H.1)
and the norms of `G` are those above. The earlier coin-space refutations in
`MVFBSDE/Acceptance/Section3.lean` stay, in the formal class only. The reviewers are AI models
of the author's family; nothing here is a human review, and these refutations are not reviewed.
