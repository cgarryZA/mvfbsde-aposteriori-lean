# Reading: Theorem 2.5 (arXiv v3 line 1482), my interpretation

See common-setting.md (included below) for the setting.

Claim: under (H.1) (and adaptedness by convention), there exists N_0 such that for every N >= N_0
the system (2.1) (= (2.6) with lambda = 1, zero sources: coefficients b, sigma, f, g, X_0 = xi_0,
Y_N = g(X_N, Law X_N)) has a unique solution in S_N: existence AND uniqueness.

- Threshold: "for all sufficiently large N": exists N_0, forall N >= N_0. N_0 may depend on the
  setting (generator, constants, perhaps the driver); the text does not say on what. The proof
  combines Cor 2.2, Lemma 2.3 and Prop 2.4 (N_0 from Prop 2.1).
- Driver: the given martingale W with E_i[Delta W_i Delta W_i^*] = tau_N I_d. Because N varies,
  either W is one process satisfying the covariance condition at every N >= N_0 (e.g. Brownian),
  or a driver W^N per N; the text leaves this open ("for each N ... W is a given martingale").
  If W may depend on N, N_0 is chosen before W (uniform over drivers). Either reading I accept,
  but the covariance condition must be required for the N in question, and W a martingale in M^2.
- xi_0 in L^2(F_0) (part of H.1(3)).
- Solution space printed: [0,T] conditions; then the existence part is false (common-setting.md,
  counterexample under H.1 with b = sigma = 0, f = x, g = x + eta). The uniqueness part is
  true in either space (Cor 2.2). Corrected: grid-time conditions.
- Uniqueness means: any two solutions in S_N coincide (a.s. at grid times / as processes; the
  processes are cell-constant, so grid equality determines them up to the value at T and the
  version).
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
