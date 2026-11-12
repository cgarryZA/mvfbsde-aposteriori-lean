### RSZ:lem:linear_existence: MVFBSDE.PaperSpec.linear_existence
Pins: manuscript RSZ 2007.07731v3; project 53cdd418e75d0279c694d2694f1f8eda2f2e7454; hash ed839d34f480cba1f090f4d141393df2 (pl-fp-v1:5774131fe7184b99269cadd017df25f0001e596c7038fdca660b6f01dfec8fd4); source source=RSZ:lem:linear_existence@52cf07dbb401f0988f1da7d743447260e3a6080d6c6e88360a28ce80138903cc
Reviewer: llm:claude-auditor-l (model, claude-auditor-l, self-declared); 2026-11-12T13:14:13Z; same model family as the author: unknown
Phase 1 specification (locked 2026-11-12T13:07:47Z):
# Reading: Lemma 2.3 (arXiv v3, line 1309). Mine.

- Hypotheses: beta1, beta2 >= 0 (any; NOT required beta1+beta2 > 0), G in R^{m x n} full rank,
  xi0 in L^2(F_0;R^n). No generator hypothesis: at lambda = 0 (b,sigma,f,g) do not enter (2.3)
  (their coefficients are multiplied by lambda = 0; b etc. still need to be defined for (2.3) to
  make sense, but nothing is assumed about them).
- Conclusion: FOR ALL N in N (no N0), (phi,psi,gamma) in M^2, eta in L^2(F_T;R^m): (2.3) with
  lambda = 0 has a solution (X,Y,Z,M) in S_N:
  Delta X_i = (-beta1 G^* Y_i + phi_i) tau_N + (-beta1 G^* Z_i + psi_i) Delta W_i,
  Delta Y_i = -(beta2 G X_i + gamma_i) tau_N + Z_i Delta W_i + Delta M_i,
  X_0 = xi0, Y_N = G X_N + eta,
  with (X,Y,Z,M) adapted, square integrable, M_0 = 0, M a martingale strongly orthogonal to W.
- Standing setting: W martingale with E_i[dW dW^*] = tau_N I_d. Conclusion holds for each N with
  W satisfying that on pi_N.
- Ambiguity (important): S_N's "martingale" in continuous time on [0,T] for a general F fails
  (see setting: if W is Brownian motion and F its filtration, piecewise-constant martingales are
  constant and solutions need not exist). I read the discrete-time grid meaning (F_{t_i}-
  martingale, E_i[dM_i dW_i^*] = 0); this is the paper's intent (Kunita-Watanabe on the grid).
- Proof (Appendix) uses Riccati recursion and the Kunita-Watanabe decomposition on the grid.

## Standing setting (my reading of arXiv v3, lines 717-1160; shared by all my units)

- T > 0; complete probability space; a complete right-continuous filtration F = (F_t)_{t in [0,T]},
  possibly larger than that of the noise. Equalities/inequalities between random quantities hold
  P-a.s., componentwise.
- Grid pi_N: t_i = i tau_N, tau_N = T/N, i in {0..N}; E_i = E[. | F_{t_i}]; Delta U_i = U_{i+1} - U_i.
- L^2(G; R^k): G-measurable square-integrable. M^2(0,T; R^k): F-adapted square-integrable processes
  (the text does not say whether "square integrable" means E|U_t|^2 < inf for each t, or
  E int |U_t|^2 dt < inf; on the grid only the values U_{t_i} matter, each in L^2(F_{t_i})).
- Driving noise W in M^2(0,T;R^d): an F-martingale (possibly piecewise constant) with
  E_i[Delta W_i (Delta W_i)^*] = tau_N I_d for every i < N. Since Proposition 2.1 quantifies over
  N, either one W satisfies this on every grid considered (e.g. Brownian motion), or W is allowed
  to depend on N. The text fixes W in the setting before the statements, so constants may
  depend on W (my reading); nothing in the proof uses W beyond the two properties.
- S_N (Def. 2.1): 4-tuples (X,Y,Z,M) in M^2 with values in R^n x R^m x R^{m x d} x R^m, constant on
  [t_i, t_{i+1}), M_0 = 0, M a martingale strongly orthogonal to W (M W^* a martingale).
  Ambiguity: "martingale" in continuous time w.r.t. F, or in discrete time on the grid w.r.t.
  (F_{t_i}). Read in continuous time with a general F (e.g. W a Brownian motion with its own
  filtration), a piecewise-constant F-martingale must be constant, so M = 0 and existence
  (Lemma 2.3) fails in general. The discrete-time reading (grid values; E_i[Delta M_i] = 0 and
  E_i[Delta M_i (Delta W_i)^*] = 0) is the one the proofs use and the one I take as the paper's
  intent. A Lean statement on the grid with the discrete-time filtration (F_{t_i}) is, for me,
  a faithful representation.
- Generator (H.1 preamble): b, sigma, f : Omega x [0,T] x R^n x R^m x R^{m x d} x P_2(R^{n+m+md})
  -> R^n, R^{n x d}, R^m; g : Omega x R^n x P_2(R^n) -> R^m, "measurable functions" (sigma-algebra
  on P_2 not named). Possibly random. The proofs use "adaptedness of the coefficients"
  (e.g. lines ~4580, ~1795): b(t_i, theta, mu) F_{t_i}-measurable in omega. H.1 does not print
  this; only H.1(3) gives b(.,.,0,delta_0) in M^2 (adapted at the origin). An adaptedness
  hypothesis on the coefficients in Lean is therefore an assumption the paper omits but its
  proof uses (to be named, not a defect of translation, but it narrows the printed statement).
- (H.1)(1) monotonicity: full-rank G in R^{m x n}, alpha >= 0, beta1, beta2 >= 0, alpha+beta1 > 0,
  beta1+beta2 > 0, beta1 > 0 if m < n, alpha > 0 and beta2 > 0 if m > n; for all t and all
  Theta_1, Theta_2 in L^2(F; ...): the expectation inequality for (b,sigma,-f) with G and the one
  for g with alpha (the "P-a.s. omega" qualifier in front of an expectation is meaningless;
  I read the condition as the expectation inequality for every pair of L^2 random variables).
- (H.1)(2): Lipschitz with L in (theta, mu) for b, sigma, f (W_2 on P_2(R^{n+m+md})), in (x, nu)
  for g, P-a.s. in omega, for all t.
- (H.1)(3): xi_0 in L^2(F_0;R^n), b(.,.,0,delta_0), sigma(...), f(...) in M^2, g(.,0,delta_0) in
  L^2(F_T;R^m).
- (2.3) [eq:MV-fbsde_exp_lambda] for lambda in [0,1], data (phi,psi,gamma) in M^2, eta in
  L^2(F_T;R^m), xi_0: for i < N
  Delta X_i = [(1-l) beta1 (-G^* Y_i) + l b(t_i,Theta_i,P_{Theta_i}) + phi_i] tau_N
            + [(1-l) beta1 (-G^* Z_i) + l sigma(t_i,Theta_i,P_{Theta_i}) + psi_i] Delta W_i,
  Delta Y_i = -[(1-l) beta2 G X_i + l f(t_i,Theta_i,P_{Theta_i}) + gamma_i] tau_N + Z_i Delta W_i
            + Delta M_i,
  X_0 = xi_0, Y_N = (1-l) G X_N + l g(X_N, P_{X_N}) + eta.
  P_U is the law of U. Expectations of b(t,Theta,P_Theta) require it to be a random variable:
  a measurability hypothesis making the expectation defined is, for me, a reading, not a
  narrowing.
- (2.1) [eq:MV-fbsde_exp]: (2.3) with lambda = 1, phi = psi = gamma = 0, eta = 0.

Comparison (verdict recorded 2026-11-12T13:13:37Z):
# Comparison: spec:MVFBSDE.PaperSpec.linear_existence vs Lemma 2.3

What matches:
- Hypotheses: beta1, beta2 >= 0 (no positivity of beta1+beta2, as printed); G in R^{m x n} with
  rank G = min(m, n) (full rank); xi0 in L^2(F_0; R^n). No generator hypothesis: gen is
  arbitrary, and at lambda = 0 it enters (2.3) only multiplied by 0 (0 * x = 0 in Lean, so no
  totalisation issue).
- Quantifiers: FOR ALL N >= 1 (no N0, as printed), driving martingale W on pi_N, admissible data
  s; then EXISTS u with u in S_N (InSN) and SolvesLambda with lam = 0: the forward equation
  dX_i = (-beta1 G^* Y_i + phi_i) tau + (-beta1 G^* Z_i + psi_i) dW_i, backward dY_i =
  -(beta2 G X_i + gamma_i) tau + Z_i dW_i + dM_i, X_0 = xi0, Y_N = G X_N + eta (the (1 - 0) and
  0 * gen terms), a.s.
- The order "xi0 fixed, then for all N and data" matches the printed order (xi0 is fixed before
  "for all N"); moving xi0 inside would be equivalent anyway.

What differs (representation choices, detail):
- R1, R2: S_N and the martingale property in discrete time on the grid. This is essential here:
  under the literal continuous-time reading of S_N (M a continuous-time F-martingale constant
  between grid points) the lemma fails in general (e.g. W a Brownian motion in its own
  filtration forces M = 0, and then (W_T)^2 has no representation Y_{N-1} + Z dW). My locked
  reading takes the discrete-time reading as the paper's intent; the Lean takes the same.
- R3, R7 as listed. W is any grid driving martingale for any filtration (the paper's W is a
  continuous-time martingale in M^2; its grid restriction is one).
- Non-vacuity: witness linear_existence_hypotheses (coin walk, n = m = d = 1, every N).

Verdict: faithful with representation choices. Coverage full, basis direct.

Witness: —
Verdict: faithful with representation choices — Representation choices and why each is harmless:
- Discrete-time S_N and grid martingales (R1, R2): the paper's objects are piecewise constant and
  every condition it uses is on grid values; I adopted this reading before seeing the Lean
  (the continuous-time reading would make the printed lemma false in general, which is not the
  paper's intent).
- W is any grid driving martingale (conditional covariance tau_N I_d, adapted, square
  integrable): the paper's W restricted to the grid is one; the statement for all such W
  contains the paper's case.
- Filtration not assumed complete or right-continuous (R3): weaker hypothesis.
- n, m, d >= 1, T > 0, N >= 1 (R7).
- The generator is an arbitrary Lean value: at lambda = 0 it does not enter the equations.

Details of the sigma-algebras checked in source:
Representation choices shared by the Proposition 2.1 family (each harmless, reasons given):
R1. Processes are their grid values: X, Y, M on indices 0..N, Z and the sources on 0..N-1, W on
    0..N. Every quantity in the statements is a grid value, so nothing is lost.
R2. Membership in S_N, the driving martingale and strong orthogonality are taken in discrete
    time for the grid sigma-algebras F_{t_i} (IsGridMartingale; StronglyOrthogonal = M_i W_i^*
    is a grid martingale). This is the discrete-time reading I adopted in my locked reading,
    the one the paper's proofs use; the literal continuous-time reading makes Lemma 2.3 false
    in general. I read the source of MemL2At, GridAdaptedL2, IsGridMartingale,
    IsDrivingMartingale, StronglyOrthogonal, InSN, Sources.Admissible, CoeffIntegrability and
    Generator.IsMeasurable in MVFBSDE/ (those declarations only): MemL2At P m X is
    StronglyMeasurable[m] X and MemLp X 2 P; GridAdaptedL2 uses m = F (gridTime T N i);
    IsGridMartingale's adapted field is StronglyMeasurable[F t_i] and its conditional
    expectation is with respect to F t_i; CoeffIntegrability puts b(., t, 0, delta_0) in
    L^2(F_t) for every t in [0,T] and g(., 0, delta_0) in L^2(F_T); Generator.IsMeasurable is
    measurability for the ambient sigma-algebra m0 (product with the Borel sets of the
    argument), for fixed t and mu. The sigma-algebras are the paper's.
R3. The filtration is any Filtration indexed by R; completeness and right-continuity are not
    assumed (weaker hypothesis; they play no role on the grid).
R4. The measurability of the H.1 preamble is required only for each fixed t and measure mu,
    jointly in (omega, theta) (weaker than joint measurability in all arguments; it is what
    makes the expectations of b(t_i, Theta_i, P_Theta_i) etc. defined). I agree this is a
    reading, not a narrowing.
R5. "M^2" for b(., ., 0, delta_0) read as "F_t-measurable and square integrable for every t in
    [0,T]" (my reading of M^2; pointwise in t).
R6. Expectations are lower Lebesgue integrals of squared extended norms (meanSq, values in
    [0, inf]), and the inequality is in [0, inf]; the left side is finite for elements of S_N,
    so this is the paper's inequality, allowing the right side to be +inf.
R7. dimensions n, m, d >= 1, T > 0, N >= 1, N0 >= 1: the paper's N is the positive integers.
R8. xibar0 is taken in L^2(F_0; R^n) (the paper prints R^m, a typo: X takes values in R^n).
R9. Theta_i = (X_i, Y_i, Z_i) in a Euclidean space with |theta|^2 = |x|^2 + |y|^2 + |z|_F^2, and
    R^{m x d} carries the Frobenius inner product tr(z1^* z2): the paper's conventions.

Coverage (recorded with the verdict): every clause, in one Lean statement
Disagreements with the author's review (shown 2026-11-12T13:13:43Z): No author review is recorded. READINGS row 22 says existence claims over the grid S_N are weaker
than the literal ones (continuous-time martingales). I agree with the logic but would add that
the literal continuous-time existence claim is false in general (W a Brownian motion in its own
filtration forces a piecewise-constant martingale M to vanish), so the grid reading is the only
one under which Lemma 2.3 holds and is the paper's intent; I classify it as a representation
choice. It may deserve a sentence in READINGS saying the literal reading fails.
