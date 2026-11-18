## Common setting (my reading of the paper's Section 2 framework; my interpretation throughout)

- Data fixed before every statement: T > 0; a complete probability space (Omega, F, P) with a
  complete right-continuous filtration (F_t) on [0,T], in general larger than the one generated
  by the noise; dimensions n, m, d.
- Grid pi_N: t_i = i tau_N, tau_N = T/N, i in {0..N}. Conditional expectation E_i = E[. | F_{t_i}].
- Driving noise W: an R^d-valued square-integrable F-adapted martingale on [0,T] ("possibly
  piecewise-constant") with E_i[dW_i dW_i^*] = tau_N I_d for all i < N. Since this condition
  involves tau_N, W is in general one martingale per grid (a family W^N); a single W (e.g. a
  Brownian motion) can serve every grid, but a piecewise-constant one cannot. The paper says
  "a given" martingale, i.e. part of the fixed setting. The statements do not quantify over W:
  my reading is that W (or the family W^N) is fixed in the setting, and thresholds and constants
  printed as "there exists" after the generator may a priori depend on everything fixed,
  including W; the proofs (N_0 via K_1, K_2 "depending only on T, L" / "on the constants in
  (H.1)", generic C "depending only on constants in (H.1)") show that they do not.
- Generator (b, sigma, f, g): random measurable functions of (omega, t, x, y, z, mu) with values
  of dimensions n, n x d, m, and g(omega, x, nu) in R^m; mu in P_2(R^{n+m+md}), nu in P_2(R^n).
  (H.1)(1) monotonicity with full-rank G in R^{m x n}, alpha, beta_1, beta_2 >= 0,
  alpha + beta_1 > 0, beta_1 + beta_2 > 0, beta_1 > 0 if m < n, alpha > 0 and beta_2 > 0 if
  m > n; inequalities in expectation for all square-integrable random (x,y,z) and their laws, at
  every t in [0,T]; g monotone with alpha. (H.1)(2) Lipschitz with L in (theta, W_2(mu)).
  (H.1)(3) integrability: xi_0 in L^2(F_0; R^n), b(.,.,0,delta_0), sigma(.,.,0,delta_0),
  f(.,.,0,delta_0) in M^2 (adapted, square integrable), g(.,0,delta_0) in L^2(F_T).
  Adaptedness of the coefficients in omega (b(., t, theta, mu) F_t-measurable, g F_T-measurable)
  is NOT printed in (H.1); the project owner's convention (which I adopt) is that it is a
  standing assumption for "the generator"; the proof of Lemma A.2 invokes "the adaptedness of the
  coefficients", for both generators (the term Phi_i contains sigma-bar and b-bar at grid
  times paired with martingale increments).
- Definition 2.1 (S_N): 4-tuples (X,Y,Z,M) in M^2(0,T) (adapted, square integrable processes
  on [0,T]) of dimensions n, m, m x d, m, constant on each [t_i, t_{i+1}), with M_0 = 0, M a
  martingale on [0,T] (w.r.t. the full filtration), strongly orthogonal to W, i.e. M W^* a
  martingale on [0,T]. A solution is a member of S_N satisfying the equations at grid indices.
  Note: the martingale and orthogonality conditions are on the whole interval. Conditions only at
  grid times (E_i[dM_i] = 0, E_i[dM_i dW_i^*] = 0) are weaker: a piecewise-constant M whose
  increment over [t_i, t_{i+1}) is revealed by F_s for some s in (t_i, t_{i+1}) satisfies them
  but is not a martingale on [0,T]. So a grid-only solution space is LARGER than S_N (it equals
  S_N when the filtration is constant between grid points). Effect: a claim about all solutions
  (stability, uniqueness) becomes stronger (broader) on the larger space; a claim of existence
  becomes weaker (narrower); a claim of unique existence is neither stronger nor weaker in
  general. The proofs of the estimates use only the grid-time consequences, so stronger
  universal claims remain true.
- Equation (2.3) (eq:MV-fbsde_exp_lambda) with parameter lambda and data
  (phi, psi, gamma) in M^2, eta in L^2(F_T; R^m), xi_0 in L^2(F_0; R^n):
  dX_i = [(1-lambda) beta_1 (-G^* Y_i) + lambda b(t_i, Theta_i, Law(Theta_i)) + phi_i] tau_N
         + [(1-lambda) beta_1 (-G^* Z_i) + lambda sigma(t_i, Theta_i, Law(Theta_i)) + psi_i] dW_i,
  dY_i = -[(1-lambda) beta_2 G X_i + lambda f(t_i, Theta_i, Law(Theta_i)) + gamma_i] tau_N
         + Z_i dW_i + dM_i,
  X_0 = xi_0, Y_N = (1-lambda) G X_N + lambda g(X_N, Law(X_N)) + eta; equalities P-a.s.
  Equation (2.1) is lambda = 1 with phi = psi = gamma = 0, eta = 0.
- Typo noted in both printings: xi-bar_0 is said to be in L^2(F_0; R^m) in Prop 2.1 (and both
  xi_0, xi-bar_0 in Lemma A.2), where the equation needs R^n. I read R^n.

# Reading: Corollary 2.2 (arXiv v3; journal Corollary 2.5), uniqueness. My interpretation.

Setting fixed; (H.1) holds for the generator (b, sigma, f, g) (and, by the convention, the
coefficients are adapted). There exists N_0 in N such that for all N >= N_0, lambda_0 in [0,1],
(phi, psi, gamma) in M^2, eta in L^2(F_T; R^m), xi_0 in L^2(F_0; R^n): equation (2.3) on pi_N
with lambda = lambda_0, the generator (b,sigma,f,g) and these data has AT MOST ONE solution in
S_N (any two solutions in S_N are equal: as processes in M^2, i.e. a.s. at every grid time, hence
everywhere by piecewise constancy; and M equal too).

- Quantifiers: N_0 after the generator and the setting (may depend on them, and on the family
  W^N), before N, lambda_0 and the data (uniform in those). No dependence of N_0 printed.
- Derivation the paper indicates: Proposition 2.1 with both data sets and generators equal;
  the RHS is 0 so LHS 0, giving equality of X, Y at grid times, Z at i < N, M at N. Equality of
  M at intermediate times follows from the equation for dY (dM_i determined by the others), or
  from the martingale property. A formal "at most one" stated as equality of X, Y, Z at grid
  indices and M at all grid indices is the paper's.
- Solution space: a grid-only martingale space (larger than S_N) gives a stronger uniqueness
  claim, still true by the same proof.
- Equality "a.s." for each time vs indistinguishability: at finitely many grid times the two
  coincide.
- Z at T: the equations use Z_i only for i < N. A member of S_N is a process on [0,T]; its value
  at T (Z_N) is constrained only by measurability and integrability. So two solutions may differ
  in Z_N, and "at most one solution in S_N", read with Z_N included, is false as printed. I read
  the paper as meaning uniqueness of the values that enter the system (X_i, Y_i, M_i for
  i <= N, Z_i for i < N), which is what Proposition 2.1's LHS controls. A formalisation that
  compares Z only at i < N (or has no Z_N) states the intended reading; one claiming equality of
  Z_N would be false; one that pins Z_N (e.g. Z_N = 0 in the space) is a representation choice.
