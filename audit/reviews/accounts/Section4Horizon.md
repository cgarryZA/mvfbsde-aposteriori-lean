## Section 4 on the horizon `[0, T]` (`MVFBSDEContinuous/PaperSpec/Section4Horizon.lean`): the author's account

Written by the statement author, for reviewers to read after their verdict. It is not a review.
Line numbers are those of the arXiv v3 source. All restatements are mine. The readings are rows
44, 18, 21 and 47 of `audit/READINGS.md` (issues #13 and #10).

### What the propositions are

The paper poses Section 4 on `[0, T]` (l. 2373–2385): a `d`-dimensional Brownian motion on
`[0, T]`, an independent `𝓕₀`, the filtration augmenting `σ(𝓕₀, W_s : s ≤ t)` by the null sets,
and (1.1) with its Itô integrals on `[0, T]`. The statements of `PaperSpec/Section4.lean` are
posed in a `BrownianSetting`, whose motion is indexed by all times. Each proposition `X_on` of
`Section4Horizon.lean` is the proposition `X` with exactly three substitutions, made
mechanically:

- `(S : BrownianSetting P d)` becomes `(S : Bridges.BrownianSettingOn P T d)` (T is quantified
  before the space in every statement, so this is well formed);
- `S.gridW T N` becomes `S.gridW N` (the values `W_{t_i}` of the finite-horizon motion);
- `SolvesMVFBSDE S T ξ₀ gen X Y Z` becomes `SolvesMVFBSDEOn S ξ₀ gen X Y Z`.

`S.filtration` is then the finite-horizon filtration. Nothing else changes, so the constants,
their order and their dependence are those of the reviewed statements. The statements covered:
`time_error_adapted`, `a_posterior_conts_adapted`, `efficient_T_adapted`,
`reliable_T_errGrid_adapted`, `a_posterior_conts_errGrid_adapted`, `deep_bsde_adapted`,
`rmk43_euler_adapted`, `rmk43_loss_adapted`, and the three `…_constant_dependence_adapted`.

### The definitions (`MVFBSDEContinuous/Horizon/Setting.lean`)

- `BrownianSettingOn` (already in `Bridges/BrownianExtension.lean`): coordinates that are
  Brownian on `[0, T]` (Gaussian increments independent of their own past, a.s. continuous
  paths), independent as `[0, T]`-paths, and `𝓕₀` independent of all of them.
- `BrownianSettingOn.filtration t`: the augmentation by the `P`-null sets of
  `𝓕₀ ⊔ σ(W^k_s : k ≤ d, 0 ≤ s ≤ min t T)`. The paper's filtration on `[0, T]`; for `t > T` it is
  frozen, and only times in `[0, T]` enter any statement.
- `IsItoIntegralAt P 𝓕 T w h t J`: `J` is a.e. strongly measurable and, for every sequence of
  step integrands on `[0, T]` adapted to `𝓕` converging to `h` in `L²(Ω × [0, t])`, the
  elementary integrals `∑ ξ_i (w_{t_{i+1} ∧ t} - w_{t_i ∧ t})` converge to `J` in `L²(Ω)`. The
  textbook definition of the `L²` Itô integral. `IsMatItoIntegralAt`: row `a` of `J` is a.s.
  `∑_j J^{aj}` with `J^{aj}` the integral of the entry `H^{aj}` (extended by zero outside
  `[0, T]`) against `W^j`, as `BrownianSetting.itoIntegral` does.
- `SolvesMVFBSDEOn`: the fields of `SolvesMVFBSDE` for `S.filtration`, with
  `∃ J, IsMatItoIntegralAt … ∧ X_t =ᵐ ξ₀ + ∫ b + J` in place of the library integral (and
  likewise for the backward equation, with the integrals at `T` and `t`). The existential is
  harmless: the integral is unique up to a null set whenever an approximating sequence exists
  (the definition asks convergence along every one), and for every integrand of
  `IsItoIntegrand` one exists (LevyStochCalc's `exists_adaptedSimple_within`). Uniqueness is not
  stated as a separate lemma.

### How they are proved, and what is not done

Proved (`Acceptance/Section4Horizon.lean`) by the arguments of the `BrownianSetting` versions:
the discrete Theorems 2.5, 3.1, 3.2 are applied on `Ω` itself, with `S.filtration` and the grid
values, which form a driving martingale (`BrownianSettingOn.isDrivingMartingale_gridW`, obtained
by pulling conditional expectations back from an extension). The one continuous-time input,
the bound of the estimator of the grid values of the solution, comes from the extension
`Ω × Ω'` by independent noise (`BrownianSettingOn.estimator_gridTuple_le`): the solution on
`[0, T]` is a solution there (`SolvesMVFBSDEOn.extend`, through `itoIntegral_extend`), and the
estimator and `R_π` are the same (`estimator_compFst`, `pathRegularity_extend`). This uses
(H.1)(2), (H.1)(3), adaptedness and (H.2); the monotonicity (H.1)(1) is used on `Ω` only, since
it does not transfer to the extension (a triple on `Ω × Ω'` need not be a function of `Ω`). No
same-space extension is claimed.

Witnesses (`Acceptance/Section4HorizonWitnesses.lean`): `BrownianSetting.restrict S T` is the
restriction of an all-times setting to `[0, T]`, with the same filtration at every `t ≤ T`
(`restrict_filtration`), and `SolvesMVFBSDE.restrict` transfers a solution. Each `_on`
statement has a witness `*_on_hypotheses`, the `T = 1` instance read in `S.restrict 1`. The
`_on` statements are clauses of the inventory ("…, on a finite horizon [0, T]"), not reviewed.

Not done: the printed (non-adapted) clauses and Lemma A.3 on `[0, T]`.

Remark 4.1 on `[0, T]`: `rmkR_vanishing_on`, `rmkR_rate_decoupling_on`
(`PaperSpec/Section4HorizonRemark.lean`, `Acceptance/Section4HorizonRemark.lean`), the printed
statements with `BrownianSettingOn` and `SolvesMVFBSDEOn`, no hypothesis added. The proof moves
the solution to the enlarged space and applies versions of the all-times results that assume
only (H.1)(2), (H.1)(3) and (H.2) (`rmkR_vanishing_of_lipschitz`,
`rmkR_rate_decoupling_of_lipschitz`), as the monotonicity condition does not transfer.

### Integrability readings (issue #10)

`MVFBSDEContinuous/Bridges/IntegrabilityReading.lean` and `IntegrabilityWitnesses.lean`; see
READINGS rows 18 and 21. In short: under (H.2) the `ℳ²` reading of (H.1)(3) implies the
pointwise one the statements use, so the Section 4 results hold under it; every refutation's
generator satisfies the `ℳ²` reading wherever it satisfies the pointwise one; without (H.2) the
two readings are incomparable for generators (`spikeGen_coeffIntegrabilityM2`,
`invGen_coeffIntegrability`). Terminal values: an equation controls those of a solution
(`memLp_terminal_of_solvesScheme`); for approximations they are not controlled, and the three
bounds of Theorem 4.2 with adapted coefficients hold for approximations whose terminal values
are only measurable (`thm42_bounds_adapted_pre`, `thm42_bounds_adapted_pre_on`).
