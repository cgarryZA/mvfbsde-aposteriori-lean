# Comparison: wp_bwd_imp_adapted vs Theorem 2.5 (arXiv v3; journal 2.8)

## The statement
For n, m, d > 0, T > 0, any space and filtration, xi_0 and adapted generator with (H.1): there is
N_0 >= 1 such that for every N >= N_0 and every driving martingale W of pi_N, (2.1) has a
solution in S_N (`IsSolution` = `InSN` and `SolvesScheme`) and any two solutions agree a.s. at
every grid index (Z at i < N).

## Item by item
- (2.1) `SolvesScheme`: as printed (drift, diffusion, driver at (t_i, Theta_i, Law Theta_i),
  X_0 = xi_0, Y_N = g(X_N, Law X_N)). Matches.
- "For all sufficiently large N": exists N_0 after the generator and xi_0. Matches. W after N_0:
  uniform in W (more than printed, and for the existence part a genuinely stronger claim).
- Unique solution: existence and a.s. equality at grid indices (no Z_N in the Lean, the intended
  reading). Matches in shape.
- Solution space (S): existence in the grid space is weaker than existence in the literal S_N;
  uniqueness in the grid space is stronger. Neither implies the other. And the literal printed
  claim is false for filtrations carrying information strictly between grid times (common note:
  W Brownian, zeta revealed at an irrational time), so the Lean is the discrete-time reading
  under which the theorem holds, not the printed definition.
- Vacuity: hypotheses hold together (linear example); the conclusion is an existence claim, so
  not vacuous.

## Verdict
Mismatched: the Lean states existence and uniqueness in the grid solution space, uniformly over
the grid's driving martingales; the printed theorem, read with Definition 2.1 as printed, is a
different claim (and false in general). The Lean is the evident intended corrected reading; it
should be declared as a correction.
## Setting: what matches and what differs (common to all nine units)

Matches:
- Generator: random coefficients b, sigma, f of (omega, t, theta, mu) and g of (omega, x, nu), the
  right dimensions; laws are `P.map`; theta = (x, y, z) in a Euclidean space with the paper's
  inner product. (H.1)(1) MonotonicityH1: constants conditions (full rank as rank = min m n,
  alpha, beta_1, beta_2 >= 0, the two sums positive, the dimension-dependent positivity) and the
  expectation inequalities for every t in [0, T] and all square-integrable random triples, with
  G^* acting on Y and on Z by left multiplication; the "P-a.s. omega" of the printed text is
  dropped, which is harmless since the printed inequalities are between expectations.
  (H.1)(2) LipschitzH1: L >= 0, one null set outside which all t and the W_2-Lipschitz bounds hold
  for laws in P_2 (the laws of square-integrable variables are in P_2, so the restriction is the
  paper's domain). Measurability from (H.1)'s preamble: jointly in (omega, theta) for fixed t, mu.
  Adaptedness (convention): F_t x Borel measurability of (omega, theta) -> b(omega, t, theta, mu),
  F_T x Borel for g. (H.1)(3): xi_0 in L^2(F_0; R^n) and the coefficients at (0, delta_0) in
  L^2(F_t) for every t, g in L^2(F_T).
- Equation (2.3) `SolvesLambda` and (2.1) `SolvesScheme`: term by term the printed systems
  (signs, (1 - lambda) beta_1 (-G^* Y_i), (1 - lambda) beta_2 G X_i, terminal
  (1 - lambda) G X_N + lambda g + eta), a.s. for each i < N; tau_N = T/N, t_i = i tau_N.
- `Tuple`: X, Y, M on {0..N}, Z on {0..N-1} (no Z_N: this settles the Z_N caveat of my
  reading in the intended way). `errorSq` is the printed left side (max over i <= N, Z sum,
  M_N), in [0, infinity]; every expectation of a squared norm is a lower Lebesgue integral in
  [0, infinity] (`meanSq`), so a non-integrable quantity counts as +infinity, as in the paper; no
  totalisation to 0.
- Sources: phi_i, psi_i, gamma_i in L^2(F_{t_i}) for i < N and eta in L^2(F_T) (the grid values
  of an M^2 process, which is all the system uses).

Representation choices I accept:
- "Square integrable process" (M^2) read pointwise in t (each time slice in L^2(F_t)), for the
  data and for the coefficients at (0, delta_0). The printed space is ambiguous; the integrated
  reading (dt x dP) would let a coefficient or datum fail to be square integrable at a grid time,
  which would make the paper's own claims (existence in S_N, a subset of M^2) fail, so the
  pointwise reading is the one the paper uses.
- Measurability of the second generator (asked in the Lean, not printed for it in Prop 2.1 or
  Lemma A.2, which ask only (H.1)(3)): the expectations on the right side need it to be
  meaningful; the paper calls it a "generator", a word its (H.1) preamble introduces for
  measurable functions.
- Arbitrary filtration (no completeness, right-continuity), arbitrary probability space in
  `Type`: more general than the paper's; harmless and in the direction of a stronger claim.

Differences of substance:
- (S) Solution space and driving martingale on the grid. `InSN` asks the components to be
  adapted and square integrable at grid times, M_0 = 0, M a martingale for the grid
  sigma-algebras (F_{t_i}) only, and M W^* a martingale for them only. Definition 2.1 asks M
  and M W^* to be martingales on [0, T] for the full filtration, for processes constant on each
  [t_i, t_{i+1}). Likewise `IsDrivingMartingale` asks W only at grid times (grid martingale,
  conditional covariance tau_N I_d), where the paper's W is a martingale on [0, T]. So the Lean
  admits more tuples and more driving martingales whenever the filtration carries information
  strictly between grid times; it agrees with the paper when the filtration is constant on each
  [t_i, t_{i+1}).
  Effect: a claim about all solutions (Proposition 2.1, Corollary 2.2, Lemma A.2) becomes
  stronger (and the proofs use only grid-time properties); an existence claim becomes weaker;
  an existence-and-uniqueness claim (Proposition 2.4, Theorem 2.5) is neither stronger nor
  weaker.
  Note on the printed text: read literally, Definition 2.1 makes existence fail. Take
  n = m = d = 1, G = 1, alpha = beta_1 = beta_2 = 1, b = -y, sigma = -z, f = x, g = x + zeta,
  W a Brownian motion (allowed: "possibly piecewise-constant"), and the filtration generated by
  W, F_0 and an independent nondegenerate zeta in L^2 revealed at a time s with s/T irrational.
  For every N, s lies strictly inside some [t_j, t_{j+1}); a solution in the literal S_N is in
  particular the (unique) grid solution, whose Y_{j+1} carries zeta with a nonzero
  coefficient; the martingale and piecewise-constancy conditions force E[Y_{j+1} | F_s] to equal
  an F_{t_j}-measurable quantity plus a multiple of W_s - W_{t_j}, which is independent of zeta:
  contradiction. So Theorem 2.5 (and Lemma 2.3) as printed are false for such filtrations, and
  the grid reading is the one under which the paper's discrete-time constructions (backward
  induction with a discrete Kunita-Watanabe decomposition) work. That makes the Lean's grid
  reading a correction of the printed definition, not a representation of it; it should be
  declared as one.
- (W) Uniformity in the driving martingale. Each statement quantifies W after N (one per grid,
  as the conditional covariance tau_N I_d requires) and after N_0 and the constants: N_0 and C
  (and c_0) are uniform over all driving martingales of the grid. The paper fixes W (or the
  family W^N) in the setting, so its printed N_0, C may depend on it; uniformity is more than
  printed, and the proofs support it (N_0 from K_1, K_2 and C depend only on (H.1)'s constants).
  For universal claims and for the "for all W, hypothesis implies conclusion" shape this makes
  the Lean stronger.
- Typo of the printing (xi-bar_0 in L^2(F_0; R^m)): the Lean has R^n, as the equation needs.
