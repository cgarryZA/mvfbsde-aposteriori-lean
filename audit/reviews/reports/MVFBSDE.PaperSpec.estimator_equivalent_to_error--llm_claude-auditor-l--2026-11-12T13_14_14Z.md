### RSZ:sec3:estimator-equivalent-to-error: MVFBSDE.PaperSpec.estimator_equivalent_to_error
Pins: manuscript RSZ 2007.07731v3; project 53cdd418e75d0279c694d2694f1f8eda2f2e7454; hash ed839d34f480cba1fc5b18443c47742e (pl-fp-v1:61fbf1ff82a012291d160f47b6c09965c2082c936fc944b0907a0e8bcbe85757); source source=RSZ:sec3:estimator-equivalent-to-error@7e58011b50eb2dd4e5c249193a0cb74167c0dd58c4aefdec4e433a7593556fd9
Reviewer: llm:claude-auditor-l (model, claude-auditor-l, self-declared); 2026-11-12T13:14:14Z; same model family as the author: unknown
Phase 1 specification (locked 2026-11-12T13:07:48Z):
# Reading: Section 3, line 1631. Mine.

"As an efficient and reliable error estimator, the quantity (3.1) [E_pi] is equivalent to the
squared L^2-error between (Xhat,Yhat,Zhat,Mhat) and the solution (X^pi,...) of (2.1)."

- E_pi(Xhat,Yhat,Zhat,Mhat) := E|Xhat_0 - xi0|^2 + E|Yhat_N - g(Xhat_N, P_{Xhat_N})|^2
  + max_{i<N} E|Xhat_{i+1} - Xhat_0 - sum_{j<=i} (b(t_j,Thetahat_j,P) tau_N + sigma(...) dW_j)|^2
  + max_{i<N} E|Yhat_{i+1} - Yhat_0 + sum_{j<=i}(f(...) tau_N - Zhat_j dW_j) - Mhat_{i+1}|^2.
- Squared L^2 error: Err := max_{i in 0..N}(E|Xhat_i - X^pi_i|^2 + E|Yhat_i - Y^pi_i|^2)
  + sum_{i<N} E|Zhat_i - Z^pi_i|^2 tau_N + E|Mhat_N - M^pi_N|^2 (the error measure of Theorems
  3.1/3.2).
- Equivalent: two-sided bound with constants: EXISTS C > 0 (and N0) such that FOR ALL N >= N0 and
  all (Xhat,...) in S_N: E_pi / C <= Err <= C E_pi, where (X^pi,...) is the (unique) solution of
  (2.1) on pi_N. Setting: (H.1) (needed for reliability, Theorem 3.2, "for all sufficiently large
  N"). C independent of N and of the approximation; depends on T, alpha, beta1, beta2, L, G (and
  the generator).
- The sentence is a consequence of Theorem 3.1 (efficiency, under H.1(2), any N where a solution
  exists) and Theorem 3.2 (reliability, under H.1, large N). Its scope: (H.1), N large enough
  that the solution exists and is unique.
- Edge: "the solution" presupposes existence/uniqueness (Theorem 2.4 for N large). A Lean
  statement may assume a solution exists and is in S_N rather than prove it; that would be
  a narrowing unless existence is supplied elsewhere; uniqueness makes "the" meaningful.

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

Comparison (verdict recorded 2026-11-12T13:13:38Z):
# Comparison: spec:MVFBSDE.PaperSpec.estimator_equivalent_to_error vs Section 3, line 1631

What matches:
- Hypotheses: (H.1) in full (AssumptionH1: measurability, monotonicity with G, alpha, beta1,
  beta2, Lipschitz with L, integrability including xi0 in L^2(F_0)). My reading: (H.1), needed
  for reliability (Theorem 3.2).
- Quantifiers: EXISTS C > 0, EXISTS N0, FOR ALL N >= max(1, N0), every approximation u_hat in
  S_N and every solution u of (2.1) in S_N (IsSolution = InSN and SolvesScheme): two-sided
  bound E_pi(u_hat)/C <= Err(u_hat, u) <= C E_pi(u_hat). C independent of N and of u_hat; N0
  as in "sufficiently large N". As locked.
- estimator = (3.1) exactly: E|X_hat_0 - xi0|^2 + E|Y_hat_N - g(X_hat_N, law)|^2 + max_{i<N}
  E|X_hat_{i+1} - X_hat_0 - sum_{j<=i} (tau b(t_j, Theta_hat_j, law) + sigma(...) dW_j)|^2 +
  max_{i<N} E|Y_hat_{i+1} - Y_hat_0 + sum_{j<=i} (tau f(...) - Z_hat_j dW_j) - M_hat_{i+1}|^2
  (Finset.Iic i = {0..i}).
- errorSq is the squared L^2 error of Theorems 3.1/3.2 (max over i <= N of the X and Y terms,
  sum of Z terms times tau_N, M at N).
- "the solution": Lean quantifies over any solution; for N >= N0 there is exactly one
  (Theorem 2.4), so this is the paper's meaning, and Lean does not assume existence beyond
  quantifying over it (if there were none the claim would be vacuous for that N; the paper's
  Theorem 2.4 gives existence for large N, and the witness exhibits a solution for every N).
- Division in [0, inf] by ofReal C with C > 0: the efficiency inequality E_pi <= C Err in the
  extended reals.

What differs:
- D1: W is quantified after C and N0 (constants uniform over the grid driving martingale), the
  paper fixes W before. Stronger than printed.
- R1-R9 (detail).
- Non-vacuity: witness estimator_equivalent_to_error_hypotheses (linear generator, coin walk,
  a solution for every N).

Verdict: broader. Coverage full, basis direct.

Witness: —
Verdict: broader — Instantiation: fix the paper's W and setting; the Lean C, N0 give, for each N >= N0, the two
inequalities between E_pi(u_hat) and the squared L^2 error for every u_hat in S_N and the
solution of (2.1) (grid restrictions). The Lean constants are in addition uniform in W.

Representation choices (harmless):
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
Disagreements with the author's review (shown 2026-11-12T13:13:44Z): No author review is recorded. READINGS rows 38 and 41: agreed (threshold N0; constants uniform
over W, which is the reason for my "broader"). No disagreement.
