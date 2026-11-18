# Reading: Proposition 2.4 (arXiv v3 line 1360), my interpretation

See common-setting.md (included below) for the setting.

Hypotheses: (H.1) for the generator (b, sigma, f, g) with constants G, alpha, beta_1, beta_2, L,
T; (adaptedness by convention). N_0 is "the natural number in Proposition 2.1": Prop 2.1 asserts
there exist N_0 and C > 0 such that its stability estimate holds for all N >= N_0, lambda_0 in
[0,1] and all pairs of solutions in S_N (the second with any generator satisfying H.1(3)). So N_0
is a number for which Prop 2.1's conclusion holds (with some C); "the" is ambiguous (any such
N_0 / the one from its proof). A faithful statement must tie N_0 to Prop 2.1's estimate in some
way (e.g. assume N_0 is a threshold for which the stability estimate holds), not let N_0 be
arbitrary. Taking N_0 from the uniqueness Corollary 2.2 instead would be a weaker link.

Let N >= N_0. Hypothesis on lambda_0: lambda_0 in [0,1) such that for every source (phi,psi,
gamma) in M^2 and eta in L^2(F_T), system (2.6) with lambda = lambda_0 has a unique solution in
S_N. (xi_0 fixed throughout, from the system; it is not quantified in the passage.)

Conclusion: there exists c_0 in (0,1), depending only on T, L, G, alpha, beta_1, beta_2, such that
for all lambda~ in [lambda_0, lambda_0 + c_0] cap [0,1] and all sources/eta, system (2.6) with
lambda = lambda~ has a unique solution in S_N (existence and uniqueness).

Quantifiers and dependence of c_0:
- "depending only on T, L, G, alpha, beta_1, beta_2" means at least that c_0 does not depend on
  lambda_0, N (>= N_0), the sources, eta, xi_0; the sentence before the proposition says "for some
  c > 0, independent of lambda_0", and Theorem 2.5's continuation needs exactly this uniformity
  in lambda_0 (finitely many steps of fixed length).
- Strong reading (R1): c_0 is a function of (T, L, G, alpha, beta_1, beta_2) alone, the same for
  every generator, driver, filtration and xi_0 with those constants. Middle reading (R2): for the
  fixed setting, one c_0 serves all N >= N_0 and all lambda_0. Weak reading (R3): c_0 chosen after
  N and lambda_0: this drops "independent of lambda_0" and is not what the text says. Note that c_0
  must also be independent of the hypothesis about lambda_0 in reading R2 (c_0 chosen before
  lambda_0, the implication inside). The proof takes c_0 = 1/sqrt(2C) with C from Prop 2.1
  (claimed to depend only on the H.1 constants), which supports R1/R2; Prop 2.1 itself does not
  print what C or N_0 depend on.
- Order I take as the paper's: forall setting & generator under H.1, [N_0 from Prop 2.1],
  exists c_0 (dep. only on constants) forall N >= N_0, forall lambda_0 in [0,1),
  (wellposed(lambda_0, N) -> forall lambda~ in [lambda_0, lambda_0+c_0] cap [0,1], wellposed(lambda~,N)).
  The printed order places c_0 after N and lambda_0 grammatically, with the dependence clause
  making it uniform.
- Solution space: printed = [0,T] conditions. Printed claim is plausibly true (contraction in a
  closed subspace), but its hypothesis fails in settings where existence fails in that space
  (common-setting.md), so it is vacuous there. A grid-space version is the corrected one.
- c_0 in (0,1) open interval; lambda~ range closed and intersected with [0,1]; lambda_0 < 1.
- "unique solution": existence and uniqueness in S_N.
- Edge: if a statement makes the hypothesis on lambda_0 unsatisfiable or N_0 arbitrary
  (e.g. N_0 = 0 with no tie), I count it as a deviation.
## Common setting of Section 2 (my reading; arXiv v3, lines 729-1170)

- (Omega, F, P) complete; filtration F = (F_t)_{t in [0,T]} complete and right-continuous, in
  general larger than the filtration of W. T > 0. Grid pi_N: t_i = i tau_N, tau_N = T/N,
  i in {0..N}; Delta U_i = U_{t_{i+1}} - U_{t_i}; E_i = E[. | F_{t_i}].
- M^2(0,T; R^k): F-adapted, square-integrable processes on [0,T] (continuous time).
- Driver W in M^2(0,T; R^d), a martingale (on [0,T]) "possibly piecewise-constant", with
  E_i[Delta W_i (Delta W_i)^*] = tau_N I_d for every i < N. W is introduced "for each N" (line
  ~845-873): the text admits that W is given for the N at hand; whether W may vary with N is left
  open. A Brownian motion is an admissible W for every N.
- Definition 2.1 (S_N): 4-tuples (X,Y,Z,M) in M^2(0,T; R^n x R^m x R^{m x d} x R^m) "defined on
  pi_N", constant on each [t_i, t_{i+1}) (i<N), with M_0 = 0, M a martingale and strongly
  orthogonal to W, the footnote defining orthogonality as (M_t W_t^*)_{0<=t<=T} a martingale.
  Read literally the martingale and orthogonality conditions are on all of [0,T] (continuous
  time). The words "defined on pi_N" give a weak hint toward a grid reading; "constant on the
  intervals" and the footnote's "0<=t<=T" support the continuous one. My reading: printed = [0,T].
- Solution: an element of S_N satisfying the system (equalities a.s., for all i < N).
- System (2.6) (eq:MV-fbsde_exp_lambda), lambda in [0,1], sources (phi,psi,gamma) in M^2(0,T)
  (only their grid values enter), eta in L^2(F_T; R^m), xi_0 in L^2(F_0; R^n), G, beta_1, beta_2:
  Delta X_i = [(1-l) b1 (-G^* Y_i) + l b(t_i, Theta_i, Law Theta_i) + phi_i] tau
             + [(1-l) b1 (-G^* Z_i) + l sigma(...) + psi_i] Delta W_i,
  Delta Y_i = -[(1-l) b2 G X_i + l f(...) + gamma_i] tau + Z_i Delta W_i + Delta M_i,
  X_0 = xi_0, Y_N = (1-l) G X_N + l g(X_N, Law X_N) + eta.
  System (2.1) (eq:MV-fbsde_exp) is (2.6) with lambda = 1 and zero sources.
- (H.1): measurable (possibly random) b, sigma, f, g; (1) monotonicity with full-rank G in
  R^{m x n}, alpha >= 0, beta_1, beta_2 >= 0, alpha+beta_1 > 0, beta_1+beta_2 > 0, beta_1 > 0 if
  m < n, alpha > 0 and beta_2 > 0 if m > n, the two expectation inequalities for all L^2 inputs
  and all t; (2) Lipschitz with L in (theta, W_2); (3) integrability of the coefficients at 0 and
  delta_0, xi_0 in L^2(F_0). Adaptedness of the coefficients: not printed; a standing assumption
  by the declared convention.

### Can existence hold in the printed space (conditions on [0,T])? My own analysis.

Let (X,Y,Z,M) be in S_N. For t in [t_i, t_{i+1}) we have M_t = M_{t_i}, and the martingale
property gives M_{t_i} = E[M_{t_{i+1}} | F_t] for all such t. Letting t increase to t_{i+1},
E[Delta M_i | F_{t_{i+1}-}] = 0: each increment of M must be orthogonal to everything known
strictly before the next grid time. In the filtration of a Brownian motion (W = B, admissible
for every N, and F_{t-} = F_t there) this forces Delta M_i = 0, i.e. M = 0. Then the backward
equation requires the terminal value to be Y_0 + sum_i (Z_i Delta W_i - (...) tau) with Z_i
F_{t_i}-measurable: a discrete stochastic integral, which a general F_T-variable is not.
Counterexample (Lemma 2.3, any N): n=m=d=1, G=1, beta_1=beta_2=0, xi_0=0, phi=psi=gamma=0,
eta = B_s^2 with 0 < s < t_1. Then X = 0, Y_N = eta, and conditioning on F_{t_1} gives
B_s^2 = Y_0 + Z_0 B_{t_1} with Y_0, Z_0 deterministic: impossible. The same works for the full
system under (H.1): b = sigma = 0, f(x) = x, g(omega, x) = x + eta(omega) (alpha = beta_2 = 1,
beta_1 = 0, m = n, eta F_T-measurable, so adapted): X = xi_0 is F_0-measurable and the same
conditioning contradiction occurs, for every N. Even with a piecewise-constant W, information
arriving strictly inside a cell (an independent Brownian motion in F) breaks existence the same
way. So I AGREE with the project: with the [0,T] solution space the existence claims (Lemma 2.3,
Theorem 2.5's existence part) are false in admissible settings; with martingale/orthogonality
conditions asked only at grid times (discrete Kunita-Watanabe), they are plausible.
Proposition 2.4 printed is an implication; it is not refuted by this, since its hypothesis
(well-posedness at lambda_0) then fails in such settings and the contraction argument works in
either space (S_N with [0,T] conditions is closed in the grid norm, because a cell-constant
process is determined by grid values and L^2 limits keep the martingale property). So printed
Prop 2.4 is plausibly true, but vacuously so in the Brownian-filtration settings above.
