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
# Reading: Proposition 2.1 (arXiv v3; journal Proposition 2.4), stability estimate

This is my interpretation of the printed text.

## Statement
Fix the setting (common section) and a generator (b, sigma, f, g) satisfying (H.1) (all three
items, plus adaptedness by the owner's convention), with constants G, alpha, beta_1, beta_2, L.
Then there exist N_0 in N and C > 0 such that for all
- N >= N_0, lambda_0 in [0,1];
- every (X,Y,Z,M) in S_N solving (2.3) on pi_N with lambda = lambda_0, generator (b,sigma,f,g),
  and SOME data (phi, psi, gamma) in M^2, eta in L^2(F_T; R^m), xi_0 in L^2(F_0; R^n);
- every (Xb,Yb,Zb,Mb) in S_N solving (2.3) on pi_N with the same lambda_0, ANOTHER generator
  (bb, sigmab, fb, gb) satisfying only (H.1)(3) (integrability; by the convention also adapted;
  no monotonicity, no Lipschitz), and some data (phib, psib, gammab), etab, xib_0 (read: R^n);

the estimate holds:
 max_{i in 0..N} ( E|X_i - Xb_i|^2 + E|Y_i - Yb_i|^2 ) + sum_{i<N} E|Z_i - Zb_i|^2 tau_N
   + E|M_N - Mb_N|^2
 <= C { E|xi_0 - xib_0|^2 + E| lambda_0 (g(Xb_N, Law Xb_N) - gb(Xb_N, Law Xb_N)) + eta - etab |^2
   + sum_{i<N} ( E| lambda_0 (f - fb)(t_i, Thetab_i, Law Thetab_i) + gamma_i - gammab_i |^2 tau_N
               + E| DRIFT_i |^2 tau_N
               + E| lambda_0 (sigma - sigmab)(t_i, Thetab_i, Law Thetab_i) + psi_i - psib_i |^2 tau_N ) }.
All coefficient differences are evaluated at the barred solution Thetab_i = (Xb_i, Yb_i, Zb_i).

## Quantifiers and dependence
- N_0 and C come after the generator (and the fixed setting: space, filtration, n, m, d, T, W).
  They come before N, lambda_0, both solutions, both data sets and the second generator: so they
  must be uniform over the second generator and all data. The statement prints nothing on what
  N_0 and C depend on. Outside the statement: the proof says the generic C depends only on the
  constants of (H.1), N_0 is fixed by K_1 (depending on T, L) and K_2 (constants of (H.1));
  Remark 3.1 (rmk:constant_dependence) says, for Theorem 3.2 (reliability)'s constant and "by examining the
  proofs of Proposition 2.1 and Theorem 3.2 (reliability)", that C depends on T, alpha, beta_1, beta_2, L,
  the spectral norms of G and of its one-sided inverse, and not explicitly on m, n, d; the
  proof of Proposition 2.4 cites Prop 2.1 with "C > 0 depending only on constants in (H.1)".
  So: a formal statement whose N_0 and C come after the generator matches the printed sentence;
  one with N_0, C chosen before d, the space, W, the generator (as functions of the constants
  only) claims more than Proposition 2.1 prints (it is the dependence claim of Remark 3.1 / the
  proof of Prop 2.4), which the proofs support.
- W: per grid (see common). Whether N_0, C may depend on the family (W^N): the printed statement
  allows it (W is fixed before); uniformity over W is more than printed but supported by the proof.

## The drift term (the parenthesis)
arXiv v3 prints for the drift term `| lambda_0( b(...) - bb(...) + phi_i - phib_i |^2` with the
parenthesis opened after lambda_0 and never closed. The journal closes it after phib_i:
`| lambda_0( b - bb + phi_i - phib_i ) |^2`. Two readings:
- (A) DRIFT_i = lambda_0 (b - bb)(t_i, Thetab_i, Law) + phi_i - phib_i, parallel to the f,
  sigma and g terms and to what the proof (eq. deltaX_stab, Lemma A.2) uses. Intended reading.
- (B, journal literal) DRIFT_i = lambda_0 ( (b - bb)(...) + phi_i - phib_i ).
Reading (B) is FALSE: take lambda_0 = 0; then (2.3) does not involve the generator; take
bb = b, identical data except phi != phib at some i (e.g. phib = phi + a nonzero constant
vector at index 0); both equations have solutions in S_N (Lemma 2.3, any N); the RHS is
C * 0 = 0 under (B), while the two solutions cannot coincide at grid times (the forward equation
would force (phi_0 - phib_0) tau_N = 0), so the LHS is > 0. Also for small lambda_0 > 0 with
fixed C it fails by scaling. The arXiv text, read literally, is ill-formed (unbalanced); its
natural completion parallel to the other three lines is (A). The CLAUDE.md of the project
(which I was told to follow) says the claim has a clause for each printing; a faithful
formalisation states (A) as the claim and, if it treats (B), refutes it.

## Other details
- The LHS max is over i in {0, ..., N} (cal N), includes i = 0 and i = N.
- E|M_N - Mb_N|^2 only at the terminal index.
- Thetab_i is defined for i < N; the g term uses Xb_N.
- Expectations of squared norms of possibly non-integrable quantities: since the second
  generator has no Lipschitz condition, (f - fb)(t_i, Thetab_i, ...) need not be square
  integrable; then the paper's RHS is +infinity and the inequality holds trivially. A formal
  version that totalises a non-integrable expectation to 0 would claim more.
- No a.s. qualifiers in the estimate (all deterministic numbers).
- Norms: Euclidean for vectors, Frobenius for matrices (Z, sigma).

## For this unit
A "dependence" version of Proposition 2.1 would state that N_0 and C depend only on constants
(T, L, G, alpha, beta_1, beta_2, possibly not on n, m, d explicitly). The Proposition itself
does not print this; Remark 3.1 and the proof of Proposition 2.4 do (for C "depending only on
constants in (H.1)"; Remark 3.1's list: T, alpha, beta_1, beta_2, L, spectral norms of G and
of (G^*G)^{-1}G^* or (GG^*)^{-1}G). If the unit claims uniformity beyond what Proposition 2.1
prints, I will say it is broader than the Proposition's text and judge whether the extra is
the paper's (Remark 3.1/proof of 2.4) and true (the proof's constants as I read them depend
on those quantities and on nothing else; whether "C depends on G" admits a constant fixed
before n, m, d is a question of how G's dimensions are handled).
