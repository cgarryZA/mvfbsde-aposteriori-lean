### RSZ:lemma:stab_a_priori_exp: MVFBSDE.PaperSpec.lemma_stab_a_priori_exp_uniform
Pins: manuscript RSZ 2007.07731v3; project 53cdd418e75d0279c694d2694f1f8eda2f2e7454; hash ed839d34f480cba1da2542ded699e7ed (pl-fp-v1:7ab18175e86803ad160b2795ed4a860b85d77cbc0aeb932559abd7a67620d34e); source source=RSZ:lemma:stab_a_priori_exp@0a468cee533b248a857e517f4a7209dc2b9e748a3100baf98e09c548058ff873
Reviewer: llm:claude-auditor-l (model, claude-auditor-l, self-declared); 2026-11-12T13:14:14Z; same model family as the author: unknown
Phase 1 specification (locked 2026-11-12T13:07:48Z):
# Reading: Lemma A.2 (arXiv v3, line 4199). Mine.

Note: the read passage shows "% \\ %& \quad" in the middle of the display and then the sigma
term; in the LaTeX source the two "%" lines are comments on their own lines and the sigma term
"+ 1/(4 eps3) |lambda0(sigmahat - sigmabar) + dpsi_i|^2" IS part of the printed inequality
(source lines 4278-4283). I read it as present.

- Hypotheses: (b,sigma,f,g) satisfies (H.1); bar generator satisfies (H.1)(3) (and measurable).
  alpha, beta1, beta2, G constants of (H.1)(1), L of (H.1)(2). N in N (any, no N0), lambda0 in
  [0,1], data (phi,psi,gamma), (phibar,...) in M^2, eta, etabar in L^2(F_T;R^m), xi0, xibar0 in
  L^2(F_0; R^m) [printed R^m; typo for R^n]; (X,Y,Z,M), (Xbar,...) in S_N solve (2.3) with lambda0,
  their generator and data (same G, beta1, beta2). delta = unbarred - barred.
- Conclusion: FOR ALL eps1, eps2, eps3 > 0:
  min{1,alpha} E|G dX_N|^2 + sum_{i<N} E[beta2 |G dX_i|^2 + beta1(|G^* dY_i|^2 + |G^* dZ_i|^2)] tau_N
  <= eps1 E|G^* dY_0|^2 + 1/(4 eps1) E|dxi0|^2 + eps2 E|G dX_N|^2
     + 1/(4 eps2) E|lambda0 (g - gbar)(Xbar_N, P_{Xbar_N}) + deta|^2
     + sum_{i<N} E[ eps2 |G dX_i|^2 + eps3 (|G^* dY_i|^2 + |G^* dZ_i|^2)
                  + (1/(4 eps2) + tau_N) |lambda0 (fhat - fbar)(t_i) + dgamma_i|^2
                  + (1/(4 eps3) + tau_N ||G||^2) |lambda0 (bhat - bbar)(t_i) + dphi_i|^2
                  + 1/(4 eps3) |lambda0 (sigmahat - sigmabar)(t_i) + dpsi_i|^2 ] tau_N
     + C_{G,beta1,beta2,L} sum_{i<N} E[|dX_i|^2 + |dY_i|^2 + |dZ_i|^2] tau_N^2,
  hat h(t_i) = h(t_i, Thetabar_i, P_{Thetabar_i}) for h = b, sigma, f (the unbarred coefficient
  along the BAR solution), bar h(t_i) = hbar(t_i, Thetabar_i, P_{Thetabar_i}). ||G|| spectral norm
  (stated in the proof; operator norm).
- Quantifiers: C_{G,beta1,beta2,L} depends ONLY on G, beta1, beta2, L: EXISTS C(G,beta1,beta2,L)
  FOR ALL (everything else: T, N, lambda0, data, solutions, bar generator, eps's, alpha, W, and
  the generator beyond its constants). A Lean C chosen after N, or depending on T or the
  generator, would weaken this. Order of eps vs C: C before eps (independent of eps).
  Since G, beta1, beta2, L are fixed by the hypotheses, "depends only on" in Lean is naturally
  rendered as: C is a function of (G, beta1, beta2, L) only, or C quantified before everything
  that may vary with those four fixed.
- Terms may be +infinity on the right (bbar along Xbar not integrable): holds trivially. The
  left side is finite (solutions in L^2). Expectations of coefficient terms need measurability.
- Omitted assumption used by the proof: adaptedness of the coefficients (E[Phi_i] = 0).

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
# Comparison: spec:MVFBSDE.PaperSpec.lemma_stab_a_priori_exp_uniform vs Lemma A.2

What matches:
- Quantifiers: FOR ALL n, m, G, beta1, beta2, L, EXISTS C > 0, then FOR ALL probability space,
  filtration, T > 0, d, generators, xi0, xi0', alpha, ..., N >= 1, lambda0, data, W, solutions,
  eps1, eps2, eps3 > 0. So C depends only on (G, beta1, beta2, L) (n, m are the size of G):
  exactly "a constant depending only on G, beta1, beta2, L". C is independent of T, alpha, d,
  N, W, the generators and eps, as printed.
- Hypotheses: gen satisfies (H.1) with these G, alpha, beta1, beta2, L (AssumptionH1, including
  xi0 in L^2(F_0)); gen' only measurable and H.1(3) for the coefficients; xi0' in L^2(F_0; R^n)
  (paper prints R^m, R8); data admissible; u, v in S_N solving (2.3) with lambda0, the same G,
  beta1, beta2, and their own generator and data.
- Inequality (StabAprioriEstimate), term by term with d = unbarred - barred:
  LHS min(1, alpha) E|G dX_N|^2 + sum_i E[beta2 |G dX_i|^2 + beta1(|G^T dY_i|^2 + |G^T dZ_i|^2)] tau;
  RHS eps1 E|G^T dY_0|^2 + 1/(4 eps1) E|dxi0|^2 + eps2 E|G dX_N|^2 + 1/(4 eps2) E|dg|^2
  + sum_i E[eps2 |G dX_i|^2 + eps3(|G^T dY_i|^2 + |G^T dZ_i|^2) + (1/(4 eps2) + tau)|df_i|^2
  + (1/(4 eps3) + tau ||G||^2)|db_i|^2 + 1/(4 eps3)|dsigma_i|^2] tau
  + C sum_i E[|dX_i|^2 + |dY_i|^2 + |dZ_i|^2] tau^2,
  with df_i = lam (f - f')(t_i, Theta^v_i, law) + gamma_i - gamma'_i etc. along the BAR solution
  v (the paper's hat/bar convention), dg = lam (g - g')(X^v_N, law) + eta - eta', and ||G|| the
  operator norm of G on Euclidean spaces (spectral norm, as the proof says). The sigma term is
  present, as in the LaTeX source (the read passage showed it after two comment lines; I
  checked the source).
- Expectations as lower integrals in [0, inf]; the left side is finite for elements of S_N, so
  the inequality is the paper's, allowing an infinite right side.

What differs:
- Only representation choices R1-R9 (detail). No broadening of the quantifier order: here W is
  quantified after C, and the paper's C also does not depend on W (it depends only on G, beta1,
  beta2, L).
- Non-vacuity: witness lemma_stab_a_priori_exp_uniform_hypotheses (two distinct solutions, every N).

Verdict: faithful with representation choices. Coverage full, basis direct.

Witness: —
Verdict: faithful with representation choices — Representation choices and why each is harmless:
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
- ||G|| as the operator norm of Matrix.toEuclideanLin G: the spectral norm the proof names.

Coverage (recorded with the verdict): every clause, in one Lean statement
Disagreements with the author's review (shown 2026-11-12T13:13:44Z): No author review is recorded. READINGS rows 35 and 40: agreed (the constant depends only on
G, beta1, beta2, L and is chosen first; the bar generator's measurability is a reading). No
disagreement. The sigma term of the display is present in the Lean, as in the source (the read
passage showed it after comment lines, which could mislead a reader of the passage alone).
