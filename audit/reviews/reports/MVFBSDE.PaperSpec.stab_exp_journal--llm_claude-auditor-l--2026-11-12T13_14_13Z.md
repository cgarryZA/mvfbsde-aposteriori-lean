### RSZ:thm:stab_exp: MVFBSDE.PaperSpec.stab_exp_journal
Pins: manuscript RSZ 2007.07731v3; project 53cdd418e75d0279c694d2694f1f8eda2f2e7454; hash ed839d34f480cba17eb1958906a2934e (pl-fp-v1:6a4dfc6b5a6e38d5c8215c80e87a5abce7cd2bb97f81325eb1a7d6e35b0cab7d); source source=RSZ:thm:stab_exp@13a36deec3b762822adcd783e4fe80895fc2802276a3992af0e2eff321313c4b
Reviewer: llm:claude-auditor-l (model, claude-auditor-l, self-declared); 2026-11-12T13:14:13Z; same model family as the author: unknown
Phase 1 specification (locked 2026-11-12T13:07:47Z):
# Reading: Proposition 2.1 of arXiv v3 as printed in the journal (its Proposition 2.4). Mine.

The passage MachineChecked gives is the arXiv text. I read the journal PDF (page 2329,
Proposition 2.4) for the printing. Everything is as in my reading of Proposition 2.1 (arXiv),
which I repeat in brief, except the drift term.

- Hypotheses: (b,sigma,f,g) satisfies (H.1) with constants G, beta1, beta2 (alpha, L); bar
  generator only (H.1(3)) (and measurable); xibar0 printed in L^2(F_0;R^m) in the journal too
  (typo for R^n).
- EXISTS N0, C > 0, FOR ALL N >= N0, lambda0 in [0,1], data, both solutions in S_N of (2.3) with
  lambda0 (same G, beta1, beta2): LHS (max_i of E|dX_i|^2 + E|dY_i|^2, plus sum E|dZ_i|^2 tau_N,
  plus E|dM_N|^2) <= C { E|dxi0|^2 + E|lambda0(g-gbar)(Xbar_N, P) + eta - etabar|^2
  + sum_{i<N} [E|lambda0 (f-fbar)(...) + gamma_i - gammabar_i|^2
  + E|lambda0 ( b(t_i,Thetabar_i,P) - bbar(t_i,Thetabar_i,P) + phi_i - phibar_i )|^2
  + E|lambda0 (sigma-sigmabar)(...) + psi_i - psibar_i|^2] tau_N }.
- The journal closes the parenthesis after phibar_i: the drift term is
  lambda0 * (b - bbar + phi_i - phibar_i). This is unambiguous in the journal PDF. Weakest
  reasonable reading = exactly this, with all other parts as in Prop. 2.1 (in particular, C
  uniform over everything except the fixed generator/setting).
- My expectation: false as printed. At lambda0 = 0 the drift perturbation drops out: take
  bar generator = generator, all data equal except phi != phibar (deterministic constant, say);
  then X != Xbar while the right side is 0. A refutation must instantiate within the hypotheses
  (H.1 for the generator with valid constants, W with the covariance property, solutions in S_N
  actually existing for both data); a nontrivial existence of the two solutions is needed (at
  lambda0 = 0 Lemma 2.3 gives them, or construct explicitly).
- For a refutation to be valid it must refute "for all choices of the fixed generator there
  exist N0, C" i.e. exhibit ONE generator satisfying H.1 for which no N0, C work; it suffices
  that for every N >= any N0 a counterexample exists (or for every C). Since RHS = 0 < LHS in
  the counterexample, any single N suffices for every C, but it must hold for arbitrarily large
  N (N >= N0 for arbitrary N0).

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
# Comparison: spec:MVFBSDE.PaperSpec.stab_exp_journal vs Proposition 2.4 of the journal
(Proposition 2.1 of arXiv v3, journal printing)

I compared with the journal PDF (Proposition 2.4) as well as with the arXiv passage.

What matches:
- Everything except the drift term is identical to the stab_exp clause, which I compared line
  by line with the printed statement (hypotheses on the generator, on the bar generator only
  H.1(3) and measurability, quantifier order N0, C before N, lambda0, data, solutions and bar
  generator; error on the left; coefficient differences along the bar solution).
- Drift term: lam * (b(t_i, Theta'_i, law) - b'(t_i, Theta'_i, law) + phi_i - phi'_i), i.e.
  lambda0 multiplies the whole bracket including phi - phibar. This is exactly the journal's
  placement of the parenthesis (closed after phibar_i), which is unambiguous in the PDF. It is
  the printed proposition in its weakest reasonable reading; not a straw man: every other part
  is the same as the clause stab_exp, whose reading of the rest I accept.
- The journal also prints xibar0 in L^2(F_0; R^m); the Lean takes R^n (typo resolution, R8).

What differs:
- D1 as for stab_exp: N0 and C are uniform over the driving martingale W on each grid (W is
  quantified after them), while the paper fixes W first. For a clause that is to be REFUTED this
  matters: the negation of the Lean clause is weaker than the negation of the printed claim
  (one could refute the Lean clause by letting W vary with the constants). A refutation is valid
  for the printed claim only if it does not use that freedom, and if it lives in a setting the
  paper allows (any complete filtration is fine; the coin-walk family W^N, one for each N, is the
  discrete reading of "a given martingale with E_i[dW dW^*] = tau_N I"). The natural
  counterexample does not use it: with lambda0 = 0, gen' = gen, equal data except phi != phi',
  the right side is 0 for every C while the left side is positive, at any N and for any
  admissible W. So the clause is refutable in a way that also refutes the printed claim.
- R1-R9 representation choices as for stab_exp (detail).
- Non-vacuity: witness stab_exp_journal_hypotheses (same as for stab_exp).

The Lean clause is the journal printing, with the same strengthening D1 as stab_exp.
Verdict: broader. Coverage full, basis direct.

Witness: —
Verdict: broader — Instantiation that recovers the printed (journal) claim: as for stab_exp, restrict the paper's
fixed W and its two solutions to the grid; the Lean conclusion is then the journal's inequality
with lambda0 (b - bbar + phi - phibar). The Lean constants are additionally uniform in W (D1).

Note for the refutation that is planned: refute with a counterexample that does not exploit D1
(e.g. lambda0 = 0, bar generator = generator, equal data except phi != phibar, so that the
right-hand side is 0 and the left-hand side positive), for every N (or for N >= any N0), with a
W admissible in the paper's setting. Such a refutation refutes the printed sentence and not a
straw man.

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
Disagreements with the author's review (shown 2026-11-12T13:13:43Z): No author review is recorded. Against audit/READINGS.md: row 38 (constants before W) applies.
I agree the clause is the journal printing. My only addition: since this clause is to be
refuted, the refutation must not exploit the freedom row 38 adds (choosing W after the
constants); a counterexample with right-hand side 0 (lambda0 = 0, same generator, phi != phibar)
avoids that and refutes the printed sentence. No other disagreement.
