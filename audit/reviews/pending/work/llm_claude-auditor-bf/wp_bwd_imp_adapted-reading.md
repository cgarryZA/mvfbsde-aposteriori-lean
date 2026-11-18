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

# Reading: Theorem 2.5 (arXiv v3; journal Theorem 2.8), well-posedness. My interpretation.

(H.1) holds for (b, sigma, f, g) with xi_0 (adapted coefficients by convention). Then there
exists N_0 such that for all N >= N_0, equation (2.1) (lambda = 1, phi = psi = gamma = 0,
eta = 0, X_0 = xi_0, Y_N = g(X_N, Law X_N)) on pi_N, driven by W (the grid's martingale), has
a unique solution in S_N (existence and uniqueness).
- N_0 after the generator, xi_0 and the setting (including the W family): "sufficiently large"
  allows dependence on all of these. A formal N_0 chosen before W (uniform over W) or before the
  generator is more than printed (true by the proofs: N_0 from Prop 2.1 depends only on
  constants).
- Solution space: the paper's S_N (martingale conditions on [0,T]). A grid-only space makes the
  existence weaker and the uniqueness stronger: neither implies the other in general; for an
  existence-and-uniqueness claim this is a change of statement, harmless only if the filtration
  is constant between grid points or the formal setting has only grid times. Z_N caveat: as in
  Corollary 2.2, the value of Z at T does not enter the equation, so literal uniqueness in S_N
  requires identifying Z_N or ignoring it.
- The equation (2.1) as printed: drift b(t_i, X_i, Y_i, Z_i, Law(X_i, Y_i, Z_i)) etc. Terminal
  "Y_N = g(X^pi_N, Law X^pi_N)" without data eta.
