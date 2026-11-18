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

# Reading: Proposition 2.4 (arXiv v3; journal Proposition 2.7), method of continuation.
My interpretation.

## Statement
(H.1) holds for (b, sigma, f, g) (with xi_0 in L^2(F_0; R^n) from (H.1)(3): xi_0 is FIXED, not
quantified; the hypothesis and conclusion quantify only over (phib, psib, gammab, etab)).
Let G, beta_1, beta_2 be the constants of (H.1)(1); "N_0 in N be the natural number in
Proposition 2.1"; N >= N_0 (N fixed). Assume there exists lambda_0 in [0,1) such that for every
(phib, psib, gammab) in M^2 and etab in L^2(F_T; R^m), (2.3) with lambda = lambda_0 and data
(phib, psib, gammab, etab) (and xi_0) has a unique solution in S_N. Then there is c_0 in (0,1),
depending only on T, L, G, alpha, beta_1, beta_2, such that for all lambda~ in
[lambda_0, lambda_0 + c_0] cap [0,1] and all such data, (2.3) with lambda = lambda~ has a unique
solution in S_N.

## Quantifiers
- Order as printed: setting, generator, N_0 (the number of Prop 2.1), N >= N_0, lambda_0 with the
  hypothesis, then exists c_0, then forall lambda~ and data. The phrase "depending only on
  T, L, G, alpha, beta_1, beta_2" says c_0 is a function of those constants: not of N, lambda_0,
  xi_0, W, the space, the generator beyond its constants, nor (literally) of d, n, m beyond what
  G carries. The sentence before the proposition: c "independent of lambda_0". So a formal c_0
  chosen before N, lambda_0, xi_0, the generator (as a function of the constants) is the printed
  dependence claim; one chosen after N and lambda_0 (plain existence) is weaker than printed
  (drops the dependence clause).
- Logical remark (mine): the conclusion is monotone in c_0 and, given stability at N with any
  finite constant uniform in lambda, well-posedness at lambda_0 propagates by finitely many steps
  to all of [lambda_0, 1]; so for N >= the Prop 2.1 threshold the conclusion holds for every
  c_0 in (0,1). The dependence clause therefore has no logical bite on its own (a fixed constant
  such as 1/2 would do) once the statement is true; it is not vacuous, but a check of "c_0
  depends only on ..." can be met trivially.

## The threshold N_0 ("the natural number in Proposition 2.1")
Prop 2.1 asserts existence of some N_0 (with some C); "the" number is not unique. Readings:
- (R1, tied/inherited) N_0 is ANY number for which the conclusion of Prop 2.1 holds for this
  generator (with some C): the claim is then for all such witnesses and all N >= N_0. Strongest
  reading. True by the argument above (any witness gives stability at N with a finite constant,
  and continuation with a small step iterates), but the paper's own proof derives c_0 = 1/sqrt(2C)
  with C the constant of Prop 2.1 "depending only on constants in (H.1)", which holds only for
  the proof's N_0, not for an arbitrary witness: under R1 together with the dependence clause the
  paper's proof does not literally apply, though the claim is still true by iteration.
- (R2, the proof's number) N_0 is the specific threshold constructed in the proof of Prop 2.1
  (depending only on constants of (H.1)); formally: there exists N_0 (which also witnesses Prop
  2.1) such that for all N >= N_0 ... .
- (R3, fresh) "there exists N_0 such that for all N >= N_0 ..." without tying it to Prop 2.1.
  Weaker than R2 (loses the link), but on its own a natural formal reading of "sufficiently
  large N".
R1 implies R2 implies R3 (given Prop 2.1 holds). The printed "the natural number in
Proposition 2.1" is closest to R1 or R2; R3 drops the link. I'd accept R1 or R2 as the paper's;
R3 as narrower/weaker (a statement that only asserts some threshold).

## Other details
- lambda_0 in [0,1) (not 1). lambda~ ranges over [lambda_0, lambda_0+c_0] cap [0,1], includes
  lambda_0 itself.
- "unique solution": existence and uniqueness in S_N; solution space caveat as in the common
  section (grid-only space: existence weaker, uniqueness stronger; and hypothesis changes
  likewise: under a grid-only space the hypothesis's uniqueness is stronger, existence weaker).
- xi_0 is the (H.1)(3) initial condition, fixed. A formal version quantifying xi_0 inside the
  hypothesis and conclusion uniformly (hypothesis for all xi_0 too) would be a different shape;
  one for an arbitrary fixed xi_0 matches.
- Adaptedness of the generator under the convention. The data processes are adapted (M^2).

## For this unit
A version carrying the dependence of c_0 (only on T, L, G, alpha, beta_1, beta_2). I will check
where c_0 is quantified (before N, lambda_0, xi_0, the generator, d?) and which N_0 reading.
