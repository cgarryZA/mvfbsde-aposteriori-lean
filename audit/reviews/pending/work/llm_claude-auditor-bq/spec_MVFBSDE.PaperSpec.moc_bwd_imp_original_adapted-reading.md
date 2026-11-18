# Reading: Proposition 2.4 (arXiv v3, line 1360), as printed (my interpretation)

Setting (Section 2): filtered probability space; T > 0; uniform grid pi_N, tau_N = T/N;
a given square-integrable martingale W (possibly piecewise constant) with
E_i[dW_i dW_i^*] = tau_N I_d on the grid; a generator (b, sigma, f, g), possibly random,
satisfying (H.1) with constants G (full rank m x n), alpha, beta_1, beta_2 (with the sign
conditions of (H.1)(1)), L, and integrability (H.1)(3), which includes a fixed initial value
xi_0 in L^2(F_0). Adaptedness of the coefficients: standing assumption (owner's convention).

Solution space S_N (Definition 2.1, printed): 4-tuples (X,Y,Z,M) in M^2 (adapted, square
integrable) on pi_N, constant on each [t_i, t_{i+1}), M_0 = 0, M a martingale on [0,T],
strongly orthogonal to W (M W^* a martingale on [0,T]). Printed: on the whole interval.

The lambda-system (2.3): forward and backward difference equations with coefficients
(1-lambda) beta_1(-G^* Y) + lambda b + phi, (1-lambda) beta_1(-G^* Z) + lambda sigma + psi,
(1-lambda) beta_2 G X + lambda f + gamma, X_0 = xi_0, Y_N = (1-lambda) G X_N + lambda g + eta,
with dM in the backward equation.

Statement:
- Hypotheses: (H.1) holds; N_0 is "the natural number in Proposition 2.1" (for this
  generator); N is any natural number >= N_0 (fixed). There is lambda_0 in [0,1) such that
  FOR EVERY source (phi, psi, gamma) in M^2 and eta in L^2(F_T), the lambda_0-system with these
  sources (and the fixed xi_0, the given W, the given generator) has a unique solution in S_N
  (existence and uniqueness).
- Conclusion: there is c_0 in (0,1), depending only on T, L, G, alpha, beta_1, beta_2, such
  that for every lambda~ in [lambda_0, lambda_0 + c_0] cap [0,1] and every source, the
  lambda~-system has a unique solution in S_N (existence and uniqueness).

Quantifiers and dependence:
- c_0 depends only on (T, L, G, alpha, beta_1, beta_2); so in particular not on N, not on
  lambda_0 (the text before the statement says "independent of lambda_0"), not on xi_0, W,
  the probability space, or the generator beyond these constants. A Lean statement in which
  c_0 is chosen after N or lambda_0 or the generator would be weaker. A statement with c_0
  chosen after the generator but before N and lambda_0 is weaker than the printed
  "depending only on" but matches the proof's use for Theorem 2.5 (which needs only
  independence from lambda_0). I count the printed dependence as part of the claim.
- How N_0 is tied to Proposition 2.1: Proposition 2.1 asserts existence of N_0 and C; "the
  natural number" is any N_0 for which Prop 2.1's conclusion holds (for some C). Prop 2.1's
  conclusion is the full stability estimate: for all N >= N_0, all lambda_0 in [0,1], all
  sources and initial values xi_0, xi_0bar, and all second generators satisfying (H.1)(3).
  The proof of 2.4 uses only the special case: same generator, xi_0bar = xi_0, same lambda_0.
  The proof sets c_0 = 1/sqrt(2C) with C the constant of Prop 2.1 (after Lipschitz bounds),
  "depending only on constants in (H.1)". A Lean premise "Prop 2.1's estimate holds with
  N_0 and C" is a faithful way to name N_0; a premise that includes more than that (a
  stronger estimate, or uniformity over spaces) would be an added hypothesis; one that is
  only the same-generator special case is weaker as a premise, which makes the claim
  stronger (fine). Whether c_0 may depend on C is a question: printed c_0 depends only on
  the listed constants, which is consistent only if C does (Remark 3.1 says so).
- Sources: phi, psi, gamma adapted square-integrable processes (on the grid), eta
  F_T-measurable square integrable. xi_0 is NOT varied: it is the fixed one from (H.1)(3).
- Nothing else is concluded (no estimate, no continuity in lambda).

Vacuity: with the printed S_N (martingale conditions on all of [0,T]) and a filtration that
is not piecewise constant (e.g. Brownian), the hypothesis "unique solvability for all
sources" may be unsatisfiable (the martingale M constant between grid points must have
increments orthogonal to F_s for s < t_{i+1}, which can force dM = 0; then existence fails
for general sources). In such settings the implication is vacuously true. That is the
printed statement's own feature, not a defect of a faithful formalisation, but it should be
recorded. In a piecewise-constant filtration the hypothesis holds at lambda_0 = 0 (Lemma
2.3 with Corollary 2.2), so the statement is not vacuous in general.
