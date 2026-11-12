### RSZ:thm:stab_exp: MVFBSDE.PaperSpec.stab_exp
Pins: manuscript RSZ 2007.07731v3; project 53cdd418e75d0279c694d2694f1f8eda2f2e7454; hash ed839d34f480cba1c2b08410881475ca (pl-fp-v1:6b660646a8076806099f187d203569610934ea5485a4f226a23c1141a35020b2); source source=RSZ:thm:stab_exp@13a36deec3b762822adcd783e4fe80895fc2802276a3992af0e2eff321313c4b
Reviewer: llm:claude-auditor-l (model, claude-auditor-l, self-declared); 2026-11-12T13:14:13Z; same model family as the author: unknown
Phase 1 specification (locked 2026-11-12T13:07:47Z):
# Reading: Proposition 2.1 (arXiv v3, line 1203), arXiv printing. My interpretation.

Setting: see the standing setting below.

Hypotheses.
- (b,sigma,f,g) satisfies all of (H.1); beta1, beta2, G (and alpha, L) are constants witnessing
  (H.1)(1). The conclusion is for those constants (any witnesses; N0, C may depend on them).
Conclusion, quantifier order: EXISTS N0 in N, C > 0 such that FOR ALL N >= N0, lambda0 in [0,1],
  data (phi,psi,gamma) in M^2, eta in L^2(F_T;R^m), xi0 in L^2(F_0;R^n), every (X,Y,Z,M) in S_N
  solving (2.3) on pi_N with lambda0, generator (b,sigma,f,g) and that data; every other
  generator (bbar,...,gbar) satisfying (H.1)(3) (and the H.1 preamble: measurable, same
  dimensions; NOT required to be monotone or Lipschitz), data (phibar,psibar,gammabar) in M^2,
  etabar in L^2(F_T;R^m), xibar0 in L^2(F_0; R^m) [printed R^m: a typo for R^n, X takes values in
  R^n; I read R^n], every (Xbar,...,Mbar) in S_N solving (2.3) with lambda0, the SAME G, beta1,
  beta2, and generator bar, with bar data:
  max_{i in 0..N} (E|X_i - Xbar_i|^2 + E|Y_i - Ybar_i|^2) + sum_{i<N} E|Z_i - Zbar_i|^2 tau_N
  + E|M_N - Mbar_N|^2
  <= C { E|xi0 - xibar0|^2 + E|lambda0 (g - gbar)(Xbar_N, P_{Xbar_N}) + eta - etabar|^2
       + sum_{i<N} ( E|lambda0 (f - fbar)(t_i, Thetabar_i, P_{Thetabar_i}) + gamma_i - gammabar_i|^2
                   + E|DRIFT_i|^2 + E|lambda0 (sigma - sigmabar)(...) + psi_i - psibar_i|^2 ) tau_N }.
  Thetabar_i = (Xbar_i, Ybar_i, Zbar_i).
- C and N0 do not depend on N, lambda0, the data, the two solutions, or the bar generator
  (uniformity over the bar generator matters). They may depend on (b,sigma,f,g) through H.1's
  constants (the proof says constants of H.1: T, L, G, alpha, beta1, beta2, dimensions); the
  statement only says "there exists", so dependence on the fixed generator and setting is
  allowed.
- Ambiguity of the drift term DRIFT_i. arXiv v3 prints "lambda0(b(...) - bbar(...) + phi_i -
  phibar_i" inside |.|^2 with the opening parenthesis after lambda0 never closed. Readings:
  (a) lambda0 (b - bbar) + phi_i - phibar_i  (parallel to the f, sigma, g terms; the proof of
      Lemma A.2 and of Prop. 2.1 uses exactly lambda0(bhat - bbar) + delta phi);
  (b) lambda0 (b - bbar + phi_i - phibar_i)  (the journal's placement; with lambda0 = 0 the drift
      perturbation then drops out, and the claim fails: take equal everything but phi != phibar).
  The arXiv text is unbalanced; I take (a) as the arXiv v3 statement, being the only reading
  consistent with the rest of the display and the proof; (b) is the journal printing (separate
  unit).
- Edge points: the right side may be +infinity (bbar evaluated along Thetabar need not be
  square integrable, since bbar need not be Lipschitz); then the inequality holds trivially.
  Expectations of coefficient terms need those to be random variables (measurability).
- Omitted assumptions the proof uses: adaptedness of the random coefficients (b(t_i, theta, mu)
  F_{t_i}-measurable), used for E[Phi_i] = 0 and the Ito-isometry step.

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
# Comparison: spec:MVFBSDE.PaperSpec.stab_exp vs Proposition 2.1 (arXiv v3)

What matches (checked line by line against my locked reading):
- Hypotheses on (b,sigma,f,g): IsMeasurable (preamble), MonotonicityH1 with G, alpha, beta1,
  beta2 (MonotonicityConstants: rank G = min(m,n) i.e. full rank; alpha, beta1, beta2 >= 0;
  alpha+beta1 > 0; beta1+beta2 > 0; m<n => beta1>0; m>n => alpha>0 and beta2>0; the coefficient
  inequality for all t in [0,T] and all L^2 random variables, with the three expectations; the
  terminal inequality with alpha), LipschitzH1 (a.s. in omega, uniformly in t, W_2 on P_2), and
  CoeffIntegrability (H.1(3) for the coefficients; xi0 in L^2(F_0) is a separate hypothesis).
  The Bochner integrals in MonotonicityH1 are of integrable functions under h8 and h9 (Lipschitz
  plus square integrability at (0, delta_0)), so no totalisation is in play.
- Quantifiers: EXISTS N0 >= 1, C > 0, FOR ALL N >= N0, lambda0 in [0,1], data s (Admissible:
  phi_i, psi_i, gamma_i in L^2(F_{t_i}), eta in L^2(F_T)), xi0 in L^2(F_0), u in S_N solving (2.3)
  [SolvesLambda: forward, backward, initial, terminal equations a.s., exactly (2.3) with
  coefficients at (t_i, Theta_i, law Theta_i)], and FOR ALL bar generator gen' with
  IsMeasurable + CoeffIntegrability only (no monotonicity or Lipschitz, as printed), data s',
  xi0', u' in S_N solving (2.3) with the same G, beta1, beta2, lambda0. C and N0 are chosen
  before N, lambda0, the data, the solutions and the bar generator: as printed.
- Conclusion: errorSq u u' = max_{i<=N}(E|dX_i|^2 + E|dY_i|^2) + sum_{i<N} E|dZ_i|^2 tau_N +
  E|dM_N|^2 <= C ( E|dxi0|^2 + E|lam (g - g')(X'_N, law X'_N) + eta - eta'|^2 + sum_{i<N} [ E|lam
  (f - f')(t_i, Theta'_i, law) + gamma_i - gamma'_i|^2 + E|lam (b - b')(...) + phi_i - phi'_i|^2 +
  E|lam (sigma - sigma')(...) + psi_i - psi'_i|^2 ] tau_N ). The coefficient differences are
  evaluated along the BAR solution: as printed.
- Drift term: lam * (b - b') + phi - phi'. arXiv v3 leaves the parenthesis unclosed; this is the
  reading (a) I locked as the arXiv statement (parallel to the f, sigma, g terms and to the
  proof). It is a resolution of a typesetting defect, not a change.

What differs:
- D1 (quantifier order, broader): the driving martingale W on pi_N is universally quantified
  INSIDE "for all N", after N0 and C. So N0 and C are uniform over all grid driving
  martingales. In the paper W is fixed in the setting before the statement, so its N0 and C may
  depend on W. The Lean statement is therefore stronger (more uniform). The proof does not use
  W beyond its covariance property, so this is the expected strengthening, but it is not what
  the sentence prints.
- R1-R9 (shared representation choices, see detail): grid processes and discrete-time S_N;
  filtration not assumed complete/right-continuous; sectionwise measurability; xibar0 in R^n.
  R3 and R4 weaken hypotheses (broader, harmless).
- No adaptedness of the random coefficients is assumed (Generator.IsAdapted is not a
  hypothesis). This matches the printed statement; the paper's proof uses adaptedness of the
  coefficients (an assumption the paper omits but its proof uses). So the statement is the
  printed one; whether it is provable without that assumption is a question for the proof, and
  if a proof needs it, the clause would have to be refuted or corrected rather than given an
  extra hypothesis.
- Non-vacuity: the witness stab_exp_hypotheses (shown by the tool, axioms only the standard
  three) exhibits, for every N, a coin-walk W, a linear generator satisfying h6-h9 and two
  distinct solutions in S_N, so the hypotheses are satisfiable for all N.

Verdict: broader (D1, R3, R4). Coverage full, basis direct.

Witness: —
Verdict: broader — Instantiation that recovers the printed claim: fix the paper's setting (complete right-continuous
filtration, a driving martingale W with the covariance property on every grid pi_N considered,
generator measurable jointly). Apply the Lean statement to the same generator and constants: it
gives N0, C. For N >= N0 take the Lean W to be (W_{t_0}, ..., W_{t_N}) (a grid martingale for
(F_{t_i}) with the conditional covariance), u and u' the grid values of the paper's two
solutions (they satisfy InSN in the discrete-time reading of S_N, and SolvesLambda), and the
grid values of the data; joint measurability implies IsMeasurable. The conclusion is the
printed inequality with the drift term read as lam(b - bbar) + phi - phibar. The Lean N0, C are
in addition independent of W (D1), and the hypotheses (any filtration, sectionwise
measurability) are weaker.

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
Disagreements with the author's review (shown 2026-11-12T13:13:42Z): No author review is recorded for this unit. Against audit/READINGS.md:
- Row 38 (N0 and constants chosen before W): agreed in substance; the author also calls the
  statements stronger than with N0 after W. That is why my verdict is "broader", not "faithful":
  the difference is real, though harmless for an acceptance theorem.
- Row 35 (measurability of the bar generator): agree it is a reading that makes the printed
  expectations defined, not a narrowing.
- Row 22 (grid S_N): agree; it is my locked reading.
- No disagreement on the drift term: the clause uses lam(b - bbar) + phi - phibar, my reading (a).
- Note (not a disagreement): the clause omits adaptedness of the coefficients, as printed; the
  paper's proof uses it. READINGS mentions sibling "_adapted" clauses; the plain clause must then
  be proved without that assumption or refuted, not silently strengthened.
