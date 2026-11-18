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

# Reading: Lemma A.2 (same number in both versions), a priori estimate. My interpretation.

## Statement
(b, sigma, f, g) satisfies (H.1) (adapted by convention); (bb, sigmab, fb, gb) satisfies (H.1)(3)
only (adapted by convention; no Lipschitz or monotonicity). alpha, beta_1, beta_2, G from (H.1)(1),
L from (H.1)(2). For any N in N (NO threshold), lambda_0 in [0,1], data (phi, psi, gamma),
(phib, psib, gammab) in M^2, eta, etab in L^2(F_T; R^m), xi_0, xib_0 in L^2(F_0) (printed R^m;
I read R^n), and (X,Y,Z,M), (Xb,Yb,Zb,Mb) in S_N solving (2.3) on pi_N with lambda = lambda_0
and the respective generator and data; with dX = X - Xb etc., d-data = differences:
for all eps_1, eps_2, eps_3 > 0,

 min{1,alpha} E|G dX_N|^2 + sum_{i<N} E[ beta_2 |G dX_i|^2 + beta_1 (|G^* dY_i|^2 + |G^* dZ_i|^2) ] tau_N
 <= eps_1 E|G^* dY_0|^2 + (1/(4 eps_1)) E|d xi_0|^2 + eps_2 E|G dX_N|^2
    + (1/(4 eps_2)) E| lambda_0 (g - gb)(Xb_N, Law Xb_N) + d eta |^2
    + sum_{i<N} E[ eps_2 |G dX_i|^2 + eps_3 (|G^* dY_i|^2 + |G^* dZ_i|^2)
        + (1/(4 eps_2) + tau_N) | lambda_0 (fhat_i - fb_i) + d gamma_i |^2
        + (1/(4 eps_3) + tau_N ||G||^2) | lambda_0 (bhat_i - bb_i) + d phi_i |^2
        + (1/(4 eps_3)) | lambda_0 (sigmahat_i - sigmab_i) + d psi_i |^2 ] tau_N
    + C_(G, beta_1, beta_2, L) sum_{i<N} E[ |dX_i|^2 + |dY_i|^2 + |dZ_i|^2 ] tau_N^2,

where hat-h_i = h(t_i, Thetab_i, Law Thetab_i) for h = b, sigma, f (FIRST generator at the
barred solution) and h-bar_i = hb(t_i, Thetab_i, Law Thetab_i) (second generator at the barred
solution); ||G|| spectral norm.

## Quantifiers and dependence
- "C_(G,beta_1,beta_2,L) is a constant depending only on G, beta_1, beta_2, L": the constant is a
  function of these four; it does not depend on N, lambda_0, the eps's, the data, the solutions,
  the second generator, T, alpha, W, the space. Literally it may depend on G as a matrix (so on n,
  m via G) but not on d. A "uniform" formal statement putting C before N, lambda_0, eps, data,
  solutions, second generator matches; putting it also before the generator (as a function of
  G, beta_1, beta_2, L only) is what "depending only on" says. Placing it after N or eps (plain
  existence per instance) is weaker than printed.
- The proof gives C explicitly (e.g. from 2 beta_1^2 ||G||^4 + 8 L^2 ||G||^2 + 2 beta_2^2 ||G||^2
  + 8 L^2 and the like); no dependence on d.
- Note the left side has min{1, alpha}; the right side has eps_2 E|G dX_N|^2 (no absorption).
- Possibly infinite expectations on the right (second generator not Lipschitz): the paper's
  inequality is then trivial; a formal version totalising non-integrable expectations to 0
  would claim more.
- Solution space: grid-only martingale conditions suffice for the proof (it uses only
  E_i[dM_i dW_i^*] = 0 and E_i[dM_i] = 0 at grid times); a larger space makes this universal
  claim stronger, still true.
