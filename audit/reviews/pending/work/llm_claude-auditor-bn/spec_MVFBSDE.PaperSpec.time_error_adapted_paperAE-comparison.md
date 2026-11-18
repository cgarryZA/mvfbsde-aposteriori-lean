# Proposition 4.1 vs `time_error_adapted_paperAE`

Conclusion: `errGrid(X,Y,Z; u.X,u.Y,u.Z) + E|u.M_N|^2 <= C (rho(tau_N)^2 + R_pi(X,Y,Z))`.
errGrid with u in place of the approximation is exactly the left side of Proposition 4.1:
max over i in {0..N} of E|X_{t_i} - X^pi_i|^2 + E|Y_{t_i} - Y^pi_i|^2, plus
sum_{i<N} E|Zbar_i - Z^pi_i|^2 tau_N; plus E|M^pi_N|^2. Right side as printed.
Quantifiers: exists C > 0, exists N_0, for all N >= N_0 (and N >= 1), for all u with
`IsSolution` (grid S_N and the scheme (2.1) driven by the grid values of W). C and N_0 do not
depend on N or u; this is "for all sufficiently large N" with C before N, as printed.

Differences:
- The solution of (2.1) is any u in the grid version of S_N (martingale and strong
  orthogonality of M asked at the grid times) rather than "the" solution in S_N of
  Definition 2.1. The paper's solution belongs to this class (the conditions on [0,T] imply the
  grid ones), so the Lean statement asserts the bound for at least the paper's solution, and
  for any further grid solution as well: broader. It does not assume existence or uniqueness.
- Hypotheses: as in the common block; none goes beyond (H.1), (H.2), the Brownian setting and
  the adaptedness convention. Not vacuous: n = m = d = 1, b = sigma = 0, f = x, g = x, G = 1
  (alpha = beta_2 = 1, beta_1 = 0) with X = xi_0, Y_t = (1+T-t) xi_0, Z = 0 meets every
  hypothesis together.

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
