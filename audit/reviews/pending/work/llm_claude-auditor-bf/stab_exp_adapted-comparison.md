# Comparison: stab_exp_adapted vs Proposition 2.1 (arXiv v3; journal 2.4), adapted coefficients

## The statement
For n, m, d > 0, T > 0, any probability space and filtration, any generator with the constants
G, alpha, beta_1, beta_2, L satisfying measurability, (H.1)(1), (H.1)(2), the coefficient part of
(H.1)(3) and adaptedness: there exist N_0 >= 1 and C > 0 such that for all N >= N_0, every
driving martingale W of pi_N, lam in [0,1], every u in S_N solving (2.3) with (gen, s, xi_0)
(s admissible, xi_0 in L^2(F_0)), every u' in S_N solving (2.3) with another generator gen'
(measurable, (H.1)(3) coefficient part, adapted) and data (s', xi_0'), errorSq(u, u') <= C {...}.

## Item by item
- Hypotheses on the first generator: (H.1) in full plus adaptedness (the convention). xi_0 of
  (H.1)(3) is quantified with the solution instead, as Prop 2.1 does. Matches.
- Second generator: (H.1)(3) coefficient part + adaptedness + measurability; no Lipschitz, no
  monotonicity. Matches my reading (adaptedness of both generators is what the convention and the
  proof's step E[Phi_i] = 0 need; measurability: representation, see common).
- Quantifiers: N_0, C after the generator, the space, the filtration and d; before N, lam, the
  solutions, the data and the second generator. As printed. N_0 >= 1 and C > 0: harmless (N_0 in
  N, C > 0 printed).
- W after N_0 and C: uniform over the grid's driving martingales; more than printed (W).
- Left side: errorSq = max over i in 0..N of (E|dX_i|^2 + E|dY_i|^2) + sum_{i<N} E|dZ_i|^2 tau_N +
  E|dM_N|^2. Matches.
- Right side: C times { E|dxi_0|^2 + E|lam (g - g')(X'_N, Law X'_N) + eta - eta'|^2 + sum_{i<N}
  [ E|lam (f - f')(t_i, Theta'_i, Law Theta'_i) + gamma_i - gamma'_i|^2 tau_N
  + E|lam (b - b')(t_i, ...) + phi_i - phi'_i|^2 tau_N + E|lam (sigma - sigma')(...) + psi_i -
  psi'_i|^2 tau_N ] }, all coefficients at the second solution. Matches, with the DRIFT term in
  reading (A): lam multiplies only b - b'. This is the corrected statement (the arXiv text leaves
  the parenthesis open; the journal's literal reading (B), with lam also multiplying
  phi - phi', is false: lam = 0, phi != phi', see my reading). The declaration is marked as a
  correction of clause 1, which is consistent.
- Expectations are lower integrals in [0, infinity]: a non-square-integrable term makes the right
  side infinite, as in the paper. No totalisation problem.
- Solution space on the grid (S): the Lean quantifies over more tuples; stronger.
- Vacuity: the hypotheses hold together, e.g. n = m = d = 1, G = 1, alpha = beta_1 = beta_2 = 1,
  b = -y, sigma = -z, f = x, g = x, deterministic, on a space carrying independent Rademacher
  variables (driving martingale sqrt(tau_N) times a Rademacher walk); solutions exist at lam = 0
  (linear system). Not vacuous.

## Verdict
Broader: the Lean claims the corrected Proposition 2.1 (drift reading A, both generators adapted)
for more tuples (grid-only martingale conditions), arbitrary filtrations, and with N_0, C uniform
in the driving martingale. Each extra is in the direction of a stronger claim and is supported
by the paper's proof as I read it.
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
