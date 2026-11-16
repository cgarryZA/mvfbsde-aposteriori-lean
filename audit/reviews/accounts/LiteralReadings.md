## Printed claims read literally (`*_literal` in `MVFBSDE/PaperSpec/Section2.lean`, `Section3.lean`): the author's account

Written by the statement author, for reviewers to read after their verdict. It is not a review.
Line numbers are those of the arXiv v3 source. All restatements are mine. The readings are rows
22, 24, 38, 78 and 79 of `audit/READINGS.md`.

### What the clauses change, and why

The clauses "as printed" of Sections 2–3 read two things on the grid only: the solution space
`𝒮_N` (martingales for the grid σ-algebras) and the driving martingale (grid values, quantified
after `N`). Read literally, the paper says more in both places, and the clauses `*_literal` say
it.

- **The solution space.** Definition 2.1 (l. 1091–1136) asks for 4-tuples in `ℳ²(0, T)`,
  constant on every `[t_i, t_{i+1})`, with `M_0 = 0` and `M` a martingale strongly orthogonal to
  `W`, the footnote saying that `M W^*` is a martingale on `[0, T]`. `Bridges.LiteralInSN`
  (`MVFBSDE/LiteralSpace.lean`) states exactly this for processes `ℝ → Ω → ·`: step processes on
  `[0, T]`, every value in `L²(𝓕_t)`, `M` and `M W^*` martingales for the whole filtration
  (`IsMartingaleOn`). The paper's quantities (the scheme, `ℰ_π`, the error) involve grid values
  only, and are evaluated at the grid tuple `literalTuple`.
- **The driver.** (2.1) is introduced "for each `N`" (l. 844), with `W` "a given (possibly
  piecewise-constant) martingale" in `ℳ²(0, T; ℝ^d)` satisfying `𝔼_i[ΔW_i ΔW_i^*] = τ_N I_d` for
  `i < N` (l. 865–873). `Bridges.IsContinuousDriver` states this of a process on `[0, T]`:
  every value in `L²(𝓕_t)`, measurable jointly in `(ω, t)`, a martingale on `[0, T]`, the
  covariance condition on the grid values. Joint measurability and the pointwise `L²` bound are
  my reading of `ℳ²`; the time-integrated bound follows (`IsContinuousDriver.lintegral_lt_top`).
- **Quantifier order of the driver.** My reading: one driver for each grid, `N ↦ W^N`, given
  with the space, the filtration and the generator, before the theorems' constants. Reasons: the
  driver sits inside "for each `N`", its condition involves `τ_N` and `i < N`, the paper allows it
  to be piecewise constant (which no single process can be while meeting the covariance condition
  on every grid), and Remark 2.1 (l. 882–887) describes it as a discrete approximation of Brownian
  increments such as a Gauss–Hermite walk, a different walk for each `N`. The theorems themselves
  (Proposition 2.1, l. 1206–1207; Theorem 3.2) quantify only `N ≥ N₀` and the solutions, so the
  family is part of the setting. Section 4's single Brownian motion is a constant family, so these
  clauses imply the single-process ones.

These are the weakest readings I can defend for the six sign-walk claims: the literal space is
contained in the grid one (`LiteralInSN.inSN`) and enters them only universally, the family comes
before the constants, and the uniqueness clause concludes only equality at grid times. So each of
these six `*_literal` clauses follows from the corresponding "as printed" clause through
`LiteralInSN.inSN` and `IsContinuousDriver.isDrivingMartingale` (an implication I have not stated
in Lean), and refuting it refutes the printed claim under every reading of these two points that
I know, except one: a single driving process serving every grid. That reading has its own
clauses, `*_single`, for all six (see "One driver for every grid" below). `wp_bwd_imp_literal` is different: its existence half asks for a literal solution,
which is more than a grid one, so it does not follow from `wp_bwd_imp`; its refutation shows that
no grid solution exists, hence no literal one.

The sources `(φ, ψ, γ, η)` of (2.3) stay grid processes: a grid source is the grid values of its
step extension, which is adapted and square integrable at every `t`, and only grid values enter
(2.3).

### `stab_exp_literal`, `stab_exp_journal_literal` (Proposition 2.1 of arXiv v3, Proposition 2.4 of the journal version)

The statement of `stab_exp` (resp. `stab_exp_journal`) with: the family of drivers inserted
after the generator's hypotheses and before `∃ N₀ … ∃ C`; the two solutions literal members
`(X, Y, Z, M)`, `(X', Y', Z', M')` for `W N`, solving (2.3) on the grid values of `W N`; and
`u, u'` naming their grid tuples, so that the bound is written exactly as in `stab_exp`.

Refutation (`stab_exp_literal_admissible`, `stab_exp_journal_literal_admissible`): the setting
and generator of `stab_exp_admissible` (`futureGrowth S` on the completed Wiener space), the
family `N ↦ S.signDriver N`, on every prime grid the step extensions of the zero tuple and of
`shiftTuple p`. Witness: `stab_exp_literal_hypotheses` (that instance, every prime `p`).

### `uniqueness_bwd_imp_literal` (Corollary 2.2 of arXiv v3, Corollary 2.5 of the journal version)

The statement of `uniqueness_bwd_imp` with the family of drivers before `N₀` and the two
solutions literal members; the conclusion is `Tuple.AEEq` of their grid tuples. Refutation:
`futureCoupling S`, the family `N ↦ S.signDriver N`, the step extensions of the zero tuple and
of `designTuple p` (`p ≥ 64` prime), whose values at `t_p` differ. Witness:
`uniqueness_bwd_imp_literal_hypotheses`.

### `wp_bwd_imp_literal` (Theorem 2.5 of arXiv v3, Theorem 2.8 of the journal version)

Existence of a literal solution of (2.1) and uniqueness at grid times, for `N ≥ N₀`, `N₀` after
the family. Refutation: `futureDrift S` with the Brownian driver on `[0, 1]` for every grid
(`S.continuousDriver 1 N (S.gridW 1 N)`); a literal solution's grid tuple would be a grid
solution, which `futureDrift_no_solvesLambda` excludes for `N ≥ 2`. Witness:
`wp_bwd_imp_literal_hypotheses`.

### `error_reliable_discrete_exp_literal`, `constant_dependence_literal`, `estimator_equivalent_to_error_literal` (Theorem 3.2, Remark 3.1, the sentence before Theorem 3.1)

The statements with the family before `C` and `N₀` (for Remark 3.1: `C` stays before the
space, as printed, and the family comes with the space, before `N₀`), `û` and `u` literal
members, `u` solving (2.1) on the grid values of `W N`. Refutations: `futureGrowth S`, the family
`N ↦ S.signDriver N`, the step extensions of the zero tuple and of `shiftTuple p`. Witness:
`error_reliable_discrete_exp_literal_hypotheses` (and the two that reuse it).

### The corrected clauses read literally (`*_literal_adapted`)

For Corollary 2.2, Theorem 3.2, Remark 3.1 and the equivalence sentence, the literal clause with
`Generator.IsAdapted` added after (H.1), named "with adapted coefficients, read literally" and
correcting the literal clause. Each is proved from the grid clause with adapted coefficients
(`MVFBSDE/Acceptance/LiteralCorrections.lean`): literal members are grid members and a driver on
`[0, T]` restricts to a grid driver, and the grid constants serve every grid driver. Witnesses
(`MVFBSDEContinuous/Acceptance/LiteralCorrectionWitnesses.lean`): the adapted generator
`cGrowthGenerator 0` (`b = 0`, `σ = -z`, `f = x`, `g = x`) on the completed Wiener space, the
drivers `N ↦ S.signDriver N`, and on every grid the deterministic literal solution `X = 1`,
`Y_i = 1 + (N - i) τ_N`, `Z = 0`, `M = 0`.

No such clause is stated for Theorem 2.5 or for Proposition 2.1: Theorem 2.5's existence half
read literally does not follow from the grid one, and on the Brownian filtration the literal
existence statements fail even with adapted data (`linear_existence_grid_not_literal`, for
(2.3) at `λ = 0` with a source); Proposition 2.1's claim had no proved correction for its
journal printing already.

### The drivers of the refutations

`S.signDriver N` (`MVFBSDEContinuous/Examples/SignDriver.lean`) is defined for every `N` before
any threshold: the sign walk `√τ_N ∑_{j<k} sgn⁺(ΔB_j)` at the grid times and, at every other
time, a right-continuous version of `t ↦ 𝔼[W_N | 𝔽_t]` (LevyStochCalc's `condExpModif`). It is a
martingale for the augmented Brownian filtration on `[0, 1]`, measurable jointly in `(ω, t)`,
with every value in `L²(𝔽_t)` and grid values the sign walk (`isContinuousDriver_signDriver`,
`gridValues_signDriver`). Its conditional covariance is that of the walk, as only grid values
enter the condition. The orthogonality condition is on `M`, which is `0` in every counterexample.

### One driver for every grid

The clauses `*_single` (`MVFBSDE/PaperSpec/Section2.lean`, `Section3.lean`) are the `*_literal`
statements with one process `W : ℝ → Ω → ℝ^d` that is a driver on `[0, T]` for every grid
(`∀ N ≥ 1, IsContinuousDriver P 𝓕 T N W`), given before the constants. The Brownian motion of a
`BrownianSetting` is such a process (`BrownianSetting.isContinuousDriver_W`), and it is the
driver of every refutation and witness below
(`MVFBSDEContinuous/Acceptance/PrintedRefutationsSingle.lean`).

- **Theorem 3.2, Remark 3.1, the equivalence of the estimator and the error.** Generator
  `levelGen S` (the anticipating field of Section 4's refutations, with `ξ₀ = 0`), the zero
  solution of (2.1) and the approximation `tripX` on the grids `π_{64^K}`: its estimator stays
  bounded while its squared error grows without bound along the levels
  (`tripX_error_exceeds`). Corrections: the `*_single_adapted` clauses, each the `*_literal_adapted`
  theorem applied to the constant family.
- **Proposition 2.1, both printings.** Generator `detGen S` of Proposition 4.1's refutation in
  both systems, `λ₀ = 1`, zero sources, on the grids `π_{64^{3J+2}}`: the solution from
  `(0, −1)` crosses the gate and the deterministic Euler solution from `0` does not, so the
  squared difference of the solutions grows without bound along these grids while the right-hand
  side is the squared difference of the initial values, `1` (`detTuple_error_exceeds`). The two printings of the drift term agree here
  as the sources vanish. No `*_single_adapted` clause is stated for Proposition 2.1: its
  correction `stab_exp_corrected` is not a literal clause.

- **Corollary 2.2.** `uniqueness_bwd_imp_single` (`MVFBSDE/PaperSpec/Section2Single.lean`),
  refuted in `MVFBSDEContinuous/Acceptance/UniquenessSingle.lean`. The sign-walk counterexample
  does not carry over (no single process has `|ΔW_i| = √τ_p` on both `π_2` and `π_3`), so the
  generator `meanGateGen` uses the law argument: with `n = m = d = 1`, `G = 1`, `α = 1`,
  `β₁ = 1/4`, `β₂ = 0`, `L = 4`, it is `b = −y + c·𝔼_μ[y]`, `σ = −z + s·𝔼_μ[y]`, `f = 0`,
  `g = x`, where at a grid time `j/p` of a prime grid `p ≥ 2^22` the field `s` is a multiple of
  `1/(p ΔB)` where `|ΔB| ≥ 8/p` and `c` is a constant on the complement, an event of probability
  at most `1/256`. Monotonicity holds in mean because the drift term acts only on that small
  event. On every such grid the zero tuple and the deterministic tuple with `Y = 1` both solve
  (2.1) from `0`. Correction: `uniqueness_bwd_imp_single_adapted`, the literal adapted theorem
  applied to the constant family. The generator lies in the paper's class: it is jointly measurable and
  not adapted on the completed Wiener space (`uniqueness_bwd_imp_single_setting`,
  `MVFBSDEContinuous/Acceptance/UniquenessSingleSetting.lean`).

The witnesses `*_single_hypotheses` and `*_single_adapted_hypotheses` show the hypotheses hold
together at these instances. None of these clauses has been reviewed.

### What is not covered

- **Lemma 2.3 and Proposition 2.4 read literally.** On the Brownian filtration the literal
  reading makes Lemma 2.3 false (`linear_existence_grid_not_literal`,
  `MVFBSDEContinuous/Bridges/LiteralBrownian.lean`: with `η = (ΔB_{N-1})²`, `G = I_1`, any
  `β₁, β₂` and any generator, (2.3) at `λ = 0` has a grid solution and no literal one). This is
  why the grid reading is kept for the existence claims, and the refutation
  `moc_bwd_imp_admissible` concerns the grid reading only. The literal reading of Proposition 2.4
  is stated, outside the inventory, as `moc_bwd_imp_literal` (`MVFBSDE/PaperSpec/PrintedGaps.lean`),
  in the style of the other `*_literal` clauses. Its hypothesis, unique literal solvability at
  `λ₀`, fails at `λ₀ = 0` on every space and filtration carrying a family of drivers, for every
  `N ≥ 1`, `G`, `β₁`, `β₂`, initial value and generator (`moc_bwd_imp_literal_hypothesis_zero`,
  `MVFBSDEContinuous/Acceptance/PrintedGaps.lean`: a source built from an increment of a finer
  driver inside the last cell has no literal solution). So the literal Lemma 2.3 is false in
  every such setting, the clause holds only vacuously at `λ₀ = 0`, and it is equivalent to its
  restriction to `λ₀ ∈ (0, 1)` (`moc_bwd_imp_literal_iff_pos`), where it is neither proved nor
  refuted: the argument at `λ₀ = 0` uses that the martingale increment on the last cell is affine
  in the driver, which fails once the generator enters. The outer hypotheses hold together
  (`moc_bwd_imp_literal_hypotheses`). For `λ₀ > 0` one class is settled
  (`MVFBSDEContinuous/Acceptance/PrintedGapsPositive.lean`): for a generator that is adapted and
  whose terminal function is affine in the state (randomness only in the additive term
  `g(ω, 0, δ₀)`), the hypothesis fails at every `λ`, so the clause holds vacuously
  (`moc_bwd_imp_literal_hypothesis_affine`, `moc_bwd_imp_literal_of_affine`; the class contains
  `terminalGenerator S 1`, `moc_bwd_imp_literal_of_affine_hypotheses`). A larger class is settled the same way
  (`MVFBSDEContinuous/Acceptance/PrintedGapsGeneral.lean`, `IsAffinePerturbation`): `b, σ, f`
  are those of an adapted generator plus bounded random linear maps of the state that need not
  be adapted, and for each law `g` is a finite combination of random affine maps of `x`
  (`moc_bwd_imp_literal_hypothesis_affinePerturbation`,
  `moc_bwd_imp_literal_of_affinePerturbation`; it contains the first class,
  `isAffinePerturbation_of_affine`). The argument needs the part of the last martingale
  increment that does not come from the source to be bilinear in data known at `t_{N−1}` and a
  fixed random vector of finite dimension. Outside the class the clause is neither proved nor
  refuted: `g` nonlinear in `x` (even deterministic), a nonlinear non-adapted dependence of
  `b, σ, f` on the state, or a random dependence on the law of infinite rank. No inventory
  clause is added for it.
