# Section 5: proofs, the rate of (5.5), and what remains

Status of the Section 5 solution claims and of the true-error claim (5.5), with the route for
the remaining Lean work. Line numbers refer to arXiv v3. "Accepted" reviews of these statements
are by AI reviewers of the author's family, not human reviews.

## Done

- `lq_true_error` restated: the left side is `errGridAt` (`Examples5/GridError.lean`), the error
  at the grid times with the control at `t_i` given by its explicit version `σ η_{t_i}`
  (READINGS rows 69, 75). The two control sums of (5.5) are then identical.
- `lq_true_error_relative` stated (clause "corrected remainder, c_g >= 0", `corrects` the printed
  clause): `|lhs - rhs| ≤ C (N^{-1} rhs^{1/2} + N^{-2})`, `C` chosen before the numerical solution.
  Proved (see below).
- `cs_Y1_zero` proved (`Examples5/CuckerSmaleY1.lean`, `Acceptance.cs_Y1_zero`; axioms
  `propext`, `Classical.choice`, `Quot.sound`). No witness.
- New general lemmas: each coordinate of `S.itoIntegral` is an `𝔽`-martingale
  (`BrownianSetting.martingale_itoIntegral_apply`), and the coordinate Itô isometry
  (`BrownianSetting.lintegral_sq_itoIntegral_apply`).

## The rate of (5.5): refuted in Lean

`MVFBSDE.Acceptance.lq_true_error_bounded_proper : ¬ PaperSpec.lq_true_error`
(`MVFBSDEContinuous/Acceptance/Section5RateBounded.lean`, `Examples5/LQEuler.lean`; axioms
`propext`, `Classical.choice`, `Quot.sound`), with the fixed family `ŷ ≡ -5`, `ẑ ≡ 0`, `K_N = 3`
indicator functions on `[0, 2]`, the margin at `t_N` at least `1/N`. The explicit solution is in
`Examples5/LQExplicit.lean` (`p`, `q`, `η ≡ 2`, `ξ = q - 2p`) and `Examples5/LQSolution.lean`
(the Ornstein–Uhlenbeck process from `contW`, its moments, `𝔼 U_t = 0`, `lqSolution_solves`).
Witnesses `lq_decouple_hypotheses`, `lq_mean_Y_hypotheses`, `lq_Z_hypotheses`,
`lq_true_error_relative_hypotheses` (all from `lq_solution_exists`). The steps are in
`audit/reviews/accounts/Section5.md`.

### The mechanism

Write `e_i = X_{t_i} - X^MS_i`, `a_i = X^MS_i - X̂_i`,
`b_i = η_{t_i} X^MS_i + ξ_{t_i} - Ŷ_i`. With `Y_{t_i} = η_{t_i} X_{t_i} + ξ_{t_i}` a.s., the
`i`-th term of the left side minus that of the right is
`2𝔼[e_i a_i] + 𝔼 e_i² + 2η_{t_i} 𝔼[e_i b_i] + η_{t_i}² 𝔼 e_i²`. Strong order one gives
`𝔼 e_i² = O(N^{-2})`; the cross terms contain `𝔼[e_i] 𝔼[a_i]`, and `𝔼 e_i` is the Euler error of
the mean equation, of exact order `N^{-1}`. The maxima over `i` must also be handled: with all
weights zero and the experiment's parameters, the maximum of the right side can sit at `i = 0`,
where `e_0 = 0`; a refutation must pick a family whose maximum is at an index where the cross
term does not vanish.

Numerical evidence (`audit/notes/sec5-rate-check.py`; evidence, not proof): parameters
`x_0 = T = c_α = 1`, `σ = 0.7`, `c_x = 4`, `h̄ = 3`, `c_g = 2`, so that `c_g = c_α √(c_x/c_α)` and
`η ≡ 2`; family `K = 3`, `ŷ_i ≡ -5`, `ẑ_i ≡ 0` for every `N` (constant weights give constant
functions, the indicator basis being a partition of `ℝ`). Both maxima at `i = N`;
`lhs - rhs ≈ -28.0/N` for `N = 4, …, 128`. With `ŷ_i ≡ 𝔼 Y_{t_i}` the difference is `≈ 9/N²`.
A second, independent check with the experiment's parameters and zero weights finds the
`X + Y` difference at `i = N` to be `≈ -0.215/N`.

### `lq_true_error_relative`: proved

`MVFBSDE.Acceptance.lq_true_error_relative : PaperSpec.lq_true_error_relative`
(`MVFBSDEContinuous/Acceptance/Section5Strong.lean`; axioms `propext`, `Classical.choice`,
`Quot.sound`). It combines `lq_true_error_relative_of_forall_strongBound`
(`Acceptance/Section5Relative.lean`), the decoupling field for `c_g ≥ 0`
(`lq_decouple_nonneg_cg`), and `lqStrongBound_of_decouple`, which proves `LqStrongBound` from the
decoupling identity taken as a hypothesis (`Examples5/LQStrong.lean`, `lq_strong_euler`).

The proof follows a supplemental derivation of the strong bound (pull request
cgarryZA/mvfbsde-aposteriori-lean#5; the handoff file is in git history, commit `8975325`), with
these differences of detail (mine):

- The local error `S_i` is defined as the residual `e_{i+1} - q_i e_i - J_i`, and only a pathwise
  upper bound of `|S_i|` is proved (for almost every `ω`, from the forward equation at the two grid
  times and, at almost every `r` of the cell, the decoupling identity and the forward equation at
  `r`; these come from the `∀ t, ∀ᵐ ω` forms by Tonelli on a measurable disagreement set,
  `ae_ae_restrict_of_forall`). The nested integral `∫_{t_i}^r Y` is bounded by `∫_{cell} |Y|`, so
  its joint measurability is used only for the running integral `∫_0^r Y` of the forward equation.
- The moment bounds are `𝔼|X_r|² ≤ 4(x_0² + c_α⁻² T 𝔼∫_0^T|Y|² + σ²T)` (constant 4 instead of 3)
  and `|ξ_t| ≤ (h̄/c_α) e^{HT/c_α} ∫_0^T |m|` (the handoff's bound without the factor
  `e^{HT/c_α}`; the representation `ξ_t = (h̄/c_α) e^{G_t/c_α} ∫_t^T m e^{-G/c_α}`,
  `G = ∫_0^· η`, is used). The Lipschitz constant of `η` is from its Möbius form, not from the
  Riccati equation. Constants are otherwise as in the handoff up to such factors; `K` is
  `1 + √((1 + H²) e^{(1+2H/c_α)T} F T³)`.
- `W` enters through the continuous version `contW`, replaced by the grid values of `W` almost
  surely at the two grid times; `𝔼[e_i J_i] = 0` by Fubini on `Ω × (t_i, t_{i+1}]`.

The orchestrator suggested an `O(N^{-1})` corrected clause. With `C` after the family that clause
is false for families that grow with `N` (the remainder is `2ε_N √rhs + ε_N²`), and with `C`
before the family it is false for unbounded families; the relative form is the one that holds
uniformly, and it gives `O(N^{-1})` for every family with bounded `rhs`.

## The solution claims

Proved (axioms `propext`, `Classical.choice`, `Quot.sound`), in
`MVFBSDEContinuous/Acceptance/Section5Solutions.lean` and `Section5Poles.lean`:

- `lq_decouple`, `lq_Z` as printed, for every real `c_g` (below); `lq_decouple_nonneg_cg`,
  `lq_mean_Y_nonneg_cg`, `lq_Z_nonneg_cg` with `0 ≤ c_g`, and the no-pole forms (below), on the
  route. `MVFBSDE.lq_decouple_of_cg_nonneg` (in `Examples5/LQGeneral.lean`) is the same
  decoupling for one solution.
- `cs_reduction`, `cs_3d` (both conjuncts; `Examples5/CuckerSmaleControl.lean`), `cs_Y1_zero`,
  with witnesses for `cs_reduction` and `cs_3d`. `IsCsRiccati` has the explicit solution
  `a = (a₊ - q a₋)/(1 - q)`, `q(t) = (2 - a₊)/(2 - a₋) e^{-2r(T-t)}`, `r = √(1 + 1/γ)`.

Route used (no Itô formula, no FBSDE uniqueness theorem): for `A ∈ 𝓕_t` the functions
`𝔼[1_A X_u]`, `𝔼[1_A Y_u]` on `[t, T]` solve the integral equations of (1.1) with the Itô
integrals removed (`SolvesMVFBSDE.setIntegral_forward/backward`, `Examples5/LQGeneralTest.lean`;
the Itô integrals are martingales); the decoupling of the resulting linear two-point problem
(`linear_decouple`, `cs_linear_decouple`, `Examples5/LQGeneralODE.lean`) gives
`𝔼[1_A Y_t] = 𝔼[1_A (η_t X_t + ξ_t)]` for all `A ∈ 𝓕_t`, hence a.s. equality. The means:
`linear_mean`. The control: `ItoStep.ae_eq_of_increment_bound` (`Examples5/LQGeneralZ.lean`):
if `𝔼|M_u - M_t - ∑_l c_l(u) ΔW^l|² ≤ K(u-t)(G_u - G_t) + K(u-t)²` for a continuous
deterministic `c`, then `Z^{a·} = c` a.e. (Euler sums against the step process `c(t_{j+1})`,
lower Itô isometry, orthogonality of martingale increments, uniform continuity). For (5.1) the
bound is `lq_increment_bound` (`Examples5/LQGeneralControl.lean`).

Remaining: `cs_reduction_converse`, started in `Examples5/CuckerSmaleConverse.lean`. Done: the
key step, `ae_eq_condExp_setIntegral` (for `U` square integrable on `Ω × [0, t]` with every `U_s`
`𝓜`-measurable, `∫_0^t U = 𝔼[∫_0^t U | 𝓜]` a.s.). Remaining, in order: (a) a function a.e.
equal to an `𝓕_t`-measurable one is `𝓕_t`-measurable (`measurableSet_augFiltration_of_null`
for `{f ≠ g}` and its measurable subsets, then `𝓕.mono`); (b) define
`X_t = pairVec (x_0 + toLp (j ↦ ∫_{[0,t]} V^j)) V_t`, `Y = pairVec 0 Y²`, `Z` = the block matrix
with zero upper block (continuous linear maps, so `InM2.map`/`IsItoIntegrand.map`); joint
measurability of `(ω, t) ↦ ∫_{[0,t]} V` from `StronglyMeasurable.integral_prod_right` on
`(Ω × ℝ) × ℝ`; (c) the upper rows of `∫ Z dW` and of `∫ csDiffusion σ dW` vanish a.s. (an
`fstHalf` version of `sndHalf_itoIntegral` and `itoIntegral_ae_zero`); (d) the equations by
halves, reusing `csGenerator_b_sndHalf`, `csGenerator_f_sndHalf` and the first-half lemmas of
`CuckerSmaleY1.lean`, as in `cs_reduction_solves` read backwards.

Classification of the printed arguments (lines 3308–3338, 3992–4013): the derivations are
cited or omitted (routine justification omitted); the explicit formulas of Section 5.1 hold
where their denominators do not vanish, and the paper states no condition on `c_g` (gap: a
missing hypothesis, or an implicit `c_g ≥ 0`, for the mean of `Y`). The reduction is correct as
stated once `Y¹_T = 0` is read for the printed `Y²_T = 0` (typo, READINGS row 72).

## The range of `c_g` (decoupling, mean, control)

The `0 ≤ c_g` of the earlier proofs entered only through the nonvanishing of the denominators of
`η` and `η̄` (`lqEta_den_pos`, `lqEtaBar_den_neg`). The proofs are now stated under that
nonvanishing on `[0, T]` (`lq_decouple_of_den`, `lq_Z_of_den`, `lq_mean_Y_of_den`), and the
condition is solved exactly (`Examples5/LQGeneralODE.lean`): with `r = √(c_x/c_α)`,
`ρ = √((h̄/(2c_α))² + c_x/c_α)`,

- `η` has no pole on `[0, T]` iff `0 < c_α r cosh(rT) + c_g sinh(rT)` (`lqEta_noPole_iff`); on
  every horizon iff `c_g ≥ -c_α r = -√(c_α c_x)` (`lqEta_noPole_forall_iff`);
- `η̄` has no pole on `[0, T]` iff `0 < c_α ρ cosh(ρT) + (c_g - h̄/2) sinh(ρT)`
  (`lqEtaBar_noPole_iff`); on every horizon iff `c_g ≥ h̄/2 - c_α ρ` (`lqEtaBar_noPole_forall_iff`).

Clauses `lq_decouple_eta_no_pole`, `lq_Z_eta_no_pole`, `lq_mean_Y_etabar_no_pole`
(`Acceptance/Section5Poles.lean`) are proved; witness at `c_g = -4` for the first two
(`Examples5/LQSolutionRate.lean`: (5.1) at `x_0 = T = c_α = 1`, `c_x = k²`, `c_g = k` is solved
by `X = p + U`, `Y = m + kU`, `Z = kσ` for any real `k` and any solution `(p, m)` of the mean
problem; `Examples5/LQNegative.lean`: `k = -4`, `h̄ = 6`). The printed mean formula is refuted
there (`lq_mean_Y_neg_cg`): `𝔼[Y_1] > 0 > c_g e^{…}`, independent of the junk value of the
divergent integral.

Printed `lq_decouple`, `lq_Z` (every `c_g`): proved (`Acceptance/Section5Poles.lean`,
`lq_decouple`, `lq_Z`; axioms `propext`, `Classical.choice`, `Quot.sound`), `accept` set on the
"as printed" clauses. Where `η` has a pole in `[0, T)`, (5.1) has no solution
(`lq_not_solves_of_pole`, `Examples5/LQPole.lean`): `Z = ση` a.e. on `[t₁, T]` for every `t₁`
past the pole (`ItoStep.ae_eq_of_increment_bound_Icc`, with `lq_increment_bound` from a left end
`t₀`), and `η² ≥ κ/(t - t*)²` (`lqEta_pole`) makes `𝔼∫|Z|²` exceed any bound. The account is in
`accounts/Section5.md`, last section.
