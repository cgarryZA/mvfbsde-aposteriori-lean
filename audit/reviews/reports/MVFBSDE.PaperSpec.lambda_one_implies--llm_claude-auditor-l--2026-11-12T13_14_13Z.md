### RSZ:sec2:lambda1-implies: MVFBSDE.PaperSpec.lambda_one_implies
Pins: manuscript RSZ 2007.07731v3; project 53cdd418e75d0279c694d2694f1f8eda2f2e7454; hash ed839d34f480cba1e044365c45999dc8 (pl-fp-v1:b92e3df799cd4d4855607f16d554143acf304294554adb1586ebf6e900545fbe); source source=RSZ:sec2:lambda1-implies@deeea7071ecd0bbc6f79641100779da8adc9257d3a3a0ea20cc6973102b1b259
Reviewer: llm:claude-auditor-l (model, claude-auditor-l, self-declared); 2026-11-12T13:14:13Z; same model family as the author: unknown
Phase 1 specification (locked 2026-11-12T13:07:48Z):
# Reading: sentence after (2.3), line 1163. Mine.

"Well-posedness of (2.3) with lambda = 1 implies that of (2.1)."
- Well-posedness: (my reading, weakest) existence and uniqueness of a solution in S_N on pi_N
  (the section's own sense: "admits a unique adapted solution"). Possible stronger sense
  (stability) not intended here.
- Quantifiers: for fixed N, generator, G, beta1, beta2, xi0: if for every (phi,psi,gamma) in M^2
  and eta in L^2(F_T) (or at least for the zero data) (2.3) with lambda = 1 has a unique
  solution in S_N, then (2.1) [same xi0, same N] has a unique solution in S_N.
- Why true: (2.3) with lambda = 1 and phi = psi = gamma = 0, eta = 0 is literally (2.1): the
  (1-lambda) terms vanish. So the solution sets coincide. The hypothesis with only the zero
  data suffices; with "for all data" the implication is weaker and still the printed sense.
- No (H.1) is needed. A Lean statement with hypothesis "for all data" is the natural reading;
  with "for zero data" it is stronger (broader). Either is fine.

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
# Comparison: spec:MVFBSDE.PaperSpec.lambda_one_implies vs the sentence after (2.3)

What matches:
- Setting: fixed n, m, d, T, probability space, filtration, xi0, generator, N >= 1, a driving
  martingale W on pi_N.
- Hypothesis h9 = well-posedness of (2.3) with lambda = 1: for every admissible data s, a
  solution in S_N exists, and any two solutions in S_N are a.s. equal at the grid times.
  Existence and uniqueness is the sense I locked ("admits a unique solution in S_N"); the
  hypothesis for all admissible data is the natural reading (it includes zero data).
- Conclusion = well-posedness of (2.1): a solution exists (IsSolution = InSN and SolvesScheme,
  whose four equations are exactly (2.1)) and any two are a.s. equal.
- G, beta1, beta2 enter (2.3) only through (1 - lambda) = 0 at lambda = 1: correct.

What differs:
- h6: AssumptionH1 (all of (H.1), including xi0 in L^2(F_0)) is assumed. The implication is true
  without it (with zero data (2.3) at lambda = 1 is literally (2.1)). The paper declares (H.1) a
  standing assumption ("Throughout this work, we shall perform the analysis under the following
  assumptions on the generator", just before (H.1)), so including it is reading the context,
  not a narrowing of the sentence. I note it as a representation choice; a version without h6
  would be strictly broader.
- R1, R2, R3 (grid processes, discrete-time S_N, any filtration).
- No witness of the hypotheses is attached to this clause, so non-vacuity is not checked by
  Lean here. h9 is satisfiable for large N by Theorem 2.4 of the paper (and is trivially
  consistent for a linear generator); the conclusion is not vacuous in any case since it is an
  implication whose hypothesis the paper shows holds.

Verdict: faithful with representation choices. Coverage full, basis direct.

Witness: —
Verdict: faithful with representation choices — Representation choices and why each is harmless:
- (H.1) assumed (AssumptionH1): the paper's standing assumption for the whole work; it does not
  restrict the cases the paper's sentence is about. (The implication itself does not need it.)
- Well-posedness read as existence and uniqueness in S_N for every admissible data set
  (phi, psi, gamma, eta); the conclusion is existence and uniqueness for (2.1). Uniqueness is
  a.s. equality at every grid time.
- Grid processes, discrete-time S_N, any filtration (as for the other clauses).
- No hypothesis witness: the hypothesis h9 is the conclusion of Theorem 2.4 of the paper at
  lambda = 1, so it is satisfiable for large N.

Sigma-algebras checked in source:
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
Disagreements with the author's review (shown 2026-11-12T13:13:43Z): No author review is recorded, and READINGS has no row for this sentence that I found. The clause
assumes AssumptionH1, which the implication does not need; I accept it as the paper's standing
assumption, but a version without it would be the stronger and still true statement. The clause
also has no witness of its hypotheses (the others have one); non-vacuity rests on Theorem 2.4.
