# Lemma A.3 vs `a_prior_time_error_adapted_paperAE`

Quantifiers: for all n, m >= 1, T > 0, G, alpha, beta_1, beta_2, L, eps_1 > 0, eps_2 > 0,
exists C > 0 such that for all d >= 1, all spaces, settings, xi_0, generators with (H.1) for
these constants (and adaptedness, sigma's measurability), all rho with (H.2), all N >= 1, all
solutions (X,Y,Z) and all grid solutions u of (2.1): the inequality.
So C depends only on eps_1, eps_2 and the constants of (H.1) (T, G, alpha, beta_1, beta_2, L,
and n, m through the type of G), not on N, the solution, xi_0, the modulus or d. Printed:
"depending only on eps_1, eps_2 and the constants in (H.1)". The Lean is uniform in d as well;
whether d counts among "the constants in (H.1)" the text leaves open (my reading), so this is at
least the printed dependence. N is arbitrary (no threshold), as printed.
Inequality (`AprioriTimeErrorBound`): dX_i = X_{t_i} - X^pi_i, dY_i = Y_{t_i} - Y^pi_i,
dZ_i = Zbar_i - Z^pi_i; left side alpha E|G dX_N|^2 + sum_{i<N} E[beta_2|G dX_i|^2 +
beta_1(|G^T dY_i|^2 + |G^T dZ_i|^2)] tau; right side sum E[eps_1(|dY_i|^2 + |dZ_i|^2) +
eps_2|dX_i|^2] tau + C(rho(tau)^2 + R_pi) + C sqrt(tau)(sum E[|dX_i|^2 + |dY_i|^2 + |dZ_i|^2] tau
+ E|M^pi_N|^2). Term by term the printed inequality; G^T dZ_i is `leftMul G^T` (n x d), norms
Frobenius. ofReal of alpha, beta's, eps's: nonnegative under (H.1) and the eps hypotheses.
Differences: u ranges over grid solutions (contains the paper's "a solution in S_N"), and C is
uniform in d: both make the statement broader.

## Hypotheses shared by the Section 4 statements (checked against the definitions shown)

- `BrownianSettingOn P T d`: d independent Brownian motions on [0,T] (Gaussian independent
  increments, a.s. continuous paths, W_0 = 0) and an initial sigma-algebra independent of the
  whole path; `S.filtration` is the null-set augmentation of F_0 v sigma(W_s, s <= t). This is
  the paper's setting; independence of F_0 from W plus independence of increments from the past
  of W gives independence of increments from F_s, so W is an F-Brownian motion. Nothing more is
  assumed about W or the space.
- `AssumptionH1`: monotonicity exactly as (2.2) (expectations, every t in [0,T], all
  square-integrable random triples, constants with the printed sign/rank conditions; full rank
  as `rank = min m n`); Lipschitz a.s. uniformly in t with W_2, for laws in P_2; integrability:
  xi_0 in L^2(F_0), g(.,0,delta_0) in L^2(F_T), and b, sigma, f at (0, delta_0) in L^2(F_t)
  *at every t*. The paper prints membership in M^2 (adapted, E int |.|^2 < inf). Pointwise
  L^2 at every t is not implied by M^2 alone, but it is implied by M^2 together with (H.2),
  which every one of these statements assumes (the modulus is finite near 0, so
  |phi(t,0,delta_0) - phi(s,0,delta_0)| is bounded and the L^2 property passes from a.e. s
  to every t). Measurability (`IsMeasurable`, per (t, mu)) is weaker than the printed joint
  measurability. So the Lean (H.1) follows from the paper's (H.1) + (H.2).
- `Generator.IsAdapted`: (omega, theta) |-> phi(omega, t, theta, mu) is F_t x Borel measurable
  (g: F_T). This is the owner's standing convention; (H.1) does not print it.
- `Generator.SigmaMeasurableW2`: joint measurability of sigma in (omega, s, theta, mu) with the
  W_2-Borel sigma-algebra on P_2. This is the printed "measurable functions" read with the Borel
  sigma-algebra of W_2 (my reading's natural choice); it is a hypothesis the paper grants.
- `TimeRegularity`: (H.2) exactly (monotone modulus on [0, inf], 0 at 0, continuous at 0,
  a.s. bound uniform in t, s, theta, mu in P_2).
- `PaperSolutionAE`: X, Y, Z in M^2 (adapted at each t, jointly measurable, E int |.|^2 < inf),
  the evaluated sigma equal dt x dP-a.e. to an M^2 process, b and f along the solution a.s.
  integrable, and both equations of (1.1) for every t, a.s., with Itô integrals against S.W.
  These are what it takes for (1.1) to make sense for an M^2 triple; nothing on the solution
  beyond the paper's (no continuity, no extra moments). "For every solution" covers "the".
- Grid objects: `stepSize = T/N`, `gridTime = k tau`, `gridW` the values of W on the grid,
  `increment` the forward difference; N >= 1 is required (harmless: tau_N is defined for N >= 1).
- Quantities, read off the definitions: `estimator` is (3.1) (with `ofTriple`, Mh = 0, i.e.
  (1.2)); `errCont` is (4.1) with the closed subintervals [t_i, t_{i+1}] (the `i + 1` is
  `↑i + 1` in N, checked in the elaborated body, so the last interval is [t_{N-1}, T]) compared
  with Xh_i, Yh_i (no Xh_N, Yh_N), and the Z integral against Zh_i; `errGrid` is (4.2) with the
  max over i in {0..N}; `pathRegularity` is (4.3); `zBar` is tau^{-1} E[int Z ds | F_{t_i}].
  All in [0, inf] (lintegrals, suprema in ENNReal), which is the paper's reading of quantities
  that may be infinite; `ENNReal.ofReal C * (...)` is C(...). `rho (ofReal tau)^2` is
  omega_bar(tau_N)^2.
- Trial space `InSN0 ... (ofTriple Xh Yh Zh)`: grid-adapted, square integrable, M = 0 (the
  martingale and orthogonality conditions are trivial for M = 0). This is S^0_N represented by
  grid values instead of piecewise-constant paths.
- Quantifier order in the statements: data (dims, T, space, setting, xi_0, generator, constants,
  hypotheses, modulus, solution), then exists C > 0, exists N_0, for all N >= max(1, N_0), for
  all approximations. That is the paper's order: C and N_0 independent of N and of the
  approximation, allowed to depend on the data.
