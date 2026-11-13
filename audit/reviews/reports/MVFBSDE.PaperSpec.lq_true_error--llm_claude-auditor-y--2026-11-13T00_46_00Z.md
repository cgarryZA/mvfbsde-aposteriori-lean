### RSZ:eq:TrueError: MVFBSDE.PaperSpec.lq_true_error
Pins: manuscript RSZ 2007.07731v3; project f27b6eba63eeb254c1c11ffd47b403e8d40bb0d5; hash ed839d34f480cba10ad891c0f6395fb3 (pl-fp-v1:6f9d1b79d748deebfb75a413e42d01c79f7fc19c79e148f6a5462eae86b2895b); source source=RSZ:eq:TrueError@24387a1a0148f1c3d9678f36ef8fd3cf82347812b34066b6841e21a250a56aca
Reviewer: llm:claude-auditor-y (model, claude-auditor-y, self-declared); 2026-11-13T00:46:00Z; same model family as the author: unknown
Phase 1 specification (locked 2026-11-13T00:39:14Z):
# Reading of (5.5) (label eq:TrueError, Section 5.1, tex line ~3478), as printed

This is my interpretation, made from the paper alone.

## Setting (Section 5.1, lines 3265-3480)
- Constants x0, T, c_a, sigma, c_x, hbar > 0 and c_g (printed list omits c_g there; later c_g = 0.3;
  I read c_g as a given real constant, positive in the experiments). W a one-dimensional Brownian
  motion on a filtered probability space (the paper's standing setting: complete, right-continuous
  filtration, possibly larger than W's).
- (X, Y, Z): the solution of the linear MV-FBSDE (5.1): dX = -(1/c_a) Y dt + sigma dW, X_0 = x0;
  dY = -(c_x X + (hbar/c_a) E[Y_t]) dt + Z dW, Y_T = c_g X_T.
- Decoupling: deterministic eta, xi with Y_t = eta_t X_t + xi_t for all t, with eta given by the
  closed form (5.2) and xi_t = (hbar/c_a) int_t^T E[Y_s] exp(-(1/c_a) int_t^s eta) ds; and
  Z_t = sigma eta_t (deterministic). The well-posedness of (5.1) is taken from the text (the
  monotonicity condition -c_x + hbar^2/(4 c_a) < 0 is stated as sufficient for (H.1)); (5.5)
  itself does not state that condition.
- Grid pi_N uniform, t_i = i T/N, tau_N = T/N, Delta W_i = W_{t_{i+1}} - W_{t_i}.
- Notation (line ~770): U_i = U_{t_i}. So X_i = X_{t_i}, Y_i = Y_{t_i}, and Z_i = Z_{t_i}
  = sigma eta_{t_i}: the POINTWISE value at the grid time (not the paper's other object
  Zbar_i = (1/tau) E_i int Z ds of Section 4). "sigma eta_i" on the right is sigma eta_{t_i}.
  Hence, read literally, the Z-sums on the two sides are identical term by term.
- Numerical solution (Xhat^P, Yhat^P, Zhat^P) on pi_N: "a given numerical solution". The text
  just above defines it through (5.3): Xhat_0 = x0, Xhat_{i+1} = Xhat_i - (1/c_a) yhat_i(Xhat_i)
  tau + sigma Delta W_i, Yhat_N = c_g Xhat_N, Yhat_i = yhat_i(Xhat_i), Zhat_i = zhat_i(Xhat_i)
  for i < N, with yhat_i, zhat_i linear combinations of the indicator basis (weights called
  "deterministic"). The sentence says "a given numerical solution" generally; I read it as
  any numerical solution on the grid driven by the same W (square-integrable, adapted), with the
  scheme's outputs as the intended instance. A narrower reading (only outputs of the hybrid
  scheme) is possible; see below.
- X^MS: explicit Euler scheme for the forward equation with drift -(1/c_a)(eta_t X + xi_t),
  driven by the same W: X^MS_0 = x0, X^MS_{i+1} = X^MS_i - (1/c_a)(eta_{t_i} X^MS_i + xi_{t_i})
  tau + sigma Delta W_i.

## The claim
LHS_N = max_{0<=i<=N} (E|X_{t_i} - Xhat_i|^2 + E|Y_{t_i} - Yhat_i|^2)
        + sum_{i=0}^{N-1} E|Z_{t_i} - Zhat_i|^2 tau_N
RHS_N = max_{0<=i<=N} (E|X^MS_i - Xhat_i|^2 + E|eta_{t_i} X^MS_i + xi_{t_i} - Yhat_i|^2)
        + sum_{i=0}^{N-1} E|sigma eta_{t_i} - Zhat_i|^2 tau_N
and LHS_N = RHS_N + O(N^{-2}).

## Quantifiers and the remainder
- O(N^{-2}) is as N -> infinity. The numerical solution depends on N (and on P, K, Lambda), so
  the claim concerns a family indexed by N. Readings:
  (S) strong: one constant C, depending only on the model constants, with |LHS_N - RHS_N| <=
      C N^{-2} for all N and all numerical solutions on pi_N.
  (W) weakest reasonable: for each family (N -> numerical solution on pi_N) there is C
      (depending on the model and the family, not on N) with |LHS_N - RHS_N| <= C N^{-2} for
      all N (equivalently for all large N, given finiteness).
  The formal statement of the printed claim should be (W) (or something at most as strong as the
  printed sentence), so that refuting it refutes every reasonable reading.
- My assessment of truth (mine): X_{t_i} - X^MS_i is the Euler error, of order N^{-1} in L^2
  (additive noise). Then E|X - Xhat|^2 - E|X^MS - Xhat|^2 = 2E[(X^MS - Xhat)(X - X^MS)] +
  E|X - X^MS|^2: the cross term is generically of order N^{-1}, not N^{-2}, unless Xhat is
  O(N^{-1})-close to X^MS. Same for the Y term (factor eta). So (5.5) as printed is, I expect,
  false even in reading (W); a true version is a relative bound such as
  |LHS - RHS| <= C (N^{-1} sqrt(RHS) + N^{-2}) (or <= eps RHS + C_eps N^{-2}).
- A refutation is not a straw man if: it refutes (W) (constant allowed to depend on the
  family); it uses the true X, Y, Z of (5.1) at pointwise grid times (Z_{t_i}) and the X^MS
  of the text with the true eta, xi; its family is a legitimate "numerical solution", ideally
  of the scheme's form (5.3) (e.g. all weights zero: Xhat = x0 + sigma W_{t_i}, Yhat_i = 0 for
  i<N, Yhat_N = c_g Xhat_N, Zhat = 0); parameters satisfying the paper's hypotheses (all
  constants > 0, ideally also the monotonicity condition, e.g. the paper's own values).
  A refutation using a family not of the scheme's form is still valid against the literal
  "a given numerical solution", but weaker against the narrow reading.

## Ambiguities
- Whether Z_i means Z_{t_i} (literal, by the notation U_i = U_{t_i}) or Zbar_i. Literal reading
  adopted.
- Whether the weights are deterministic or random (trained on independent samples); the text
  calls them deterministic.
- c_g's sign is not stated in the list of positive constants.
- Whether the closed forms (5.2) are part of the claim or just the decoupling field
  Y = eta X + xi; I read eta, xi as the true decoupling coefficients (which (5.2) gives).

Comparison (verdict recorded 2026-11-13T00:45:32Z):
# Comparison: spec lq_true_error (clause "as printed") against (5.5)

Matches (checked against my locked reading):
- Model: lqGenerator gives b = -(1/c_a) y, sigma constant, f = c_x x + (hbar/c_a) E[Y] (through
  the law of the triple), g = c_g x; with the paper's convention dY = -f dt + Z dW this is (5.1).
  Initial value x0 constant. Solution notion SolvesMVFBSDE: X, Y in M^2 for the augmented
  right-continuous Brownian filtration with an independent initial sigma-field, Z an Ito
  integrand, the integral equations holding a.s. for each t. X_t, Y_t are thus determined in L^2
  at each t, so E|X_{t_i} - Xhat_i|^2 and E|Y_{t_i} - Yhat_i|^2 are well defined.
- LHS (errGridAt): sup over i in Fin (N+1) of (E|X_{t_i} - Xhat_i|^2 + E|Y_{t_i} - Yhat_i|^2)
  plus sum over i in Fin N of E|Zg_i - Zhat_i|^2 tau_N: index ranges 0..N and 0..N-1 as printed.
- RHS: the same with X^MS (lqXMS: explicit Euler with drift -(1/c_a)(eta_t x + xi_t),
  diffusion sigma, same grid values of W, X^MS_0 = x0), eta_{t_i} X^MS_i + xi_{t_i}, and
  sigma eta_{t_i}. eta is the closed form (5.2) (lqEta, transcribed term by term); xi is (5.2)'s
  integral with m(s) = E[Y_s] of the given solution (lqXi). Matches.
- Numerical solution: hybridX/Y/Z are (5.3) exactly: Xhat_0 = x0, Xhat_{i+1} = Xhat_i -
  (1/c_a) yhat_i(Xhat_i) tau + sigma Delta W_i, Yhat_N = c_g Xhat_N, Yhat_i = yhat_i(Xhat_i),
  Zhat_i = zhat_i(Xhat_i), with yhat_i, zhat_i = weights times the indicator basis of lines
  3386-3393 (indicatorBasis, K >= 3; I checked the cell endpoints against the printed ones).
- Remainder: "exists C, for all N >= 1, lhs <= rhs + C/N^2 and rhs <= lhs + C/N^2", with C
  chosen after the parameters, the solution and the whole family (K(.), xmin, xmax, weights
  a N i, b N i). This is my reading (W), the weakest reasonable reading of O(N^{-2}): the
  constant may depend on the family, not on N. So a refutation of this proposition is not a
  refutation of a straw man on the quantifier side.
- Pointwise Z on the left: the Lean puts sigma * eta_{t_i} in place of Z_{t_i}. The paper
  writes U_i = U_{t_i} (so Z_i = Z_{t_i}) and states Z_t = sigma eta_t for all t; the Lean
  uses that identity instead of a pointwise value of an Ito integrand (which is only defined
  dt x dP-a.e.). With it the two Z-sums coincide, as they do in the literal reading. It is
  the pointwise reading, not Zbar_i.

Differences (each named in the detail file):
1. Z_{t_i} on the left is given as sigma eta_{t_i} (paper's own identity), not read from Z.
2. The family class: deterministic weights depending on N and i, K depending on N, but one
   computational domain [xmin, xmax] for all N; random (trained) weights are not covered.
   This restricts the universally quantified family, so the Lean proposition claims no more
   than (W); its negation implies the negation of (W). Harmless for a refuted clause.
3. Parameters: c_g ranges over all reals and xmin, xmax are unconstrained (xmin <= xmax not
   required); the monotonicity condition is not assumed. This makes the universal claim cover
   more instances; a refutation is valid only if it uses an instance inside the paper's
   setting (checked below).
4. ENNReal values (sup, sums, meanSq as lintegrals): harmless; in the refutation the values
   are finite.

The refutation (MVFBSDE.Acceptance.lq_true_error_bounded, statement read after lock): uses
x0 = T = c_a = 1, sigma = 0.7, c_x = 4, hbar = 3, c_g = 2 (all positive; -c_x + hbar^2/(4c_a)
= -7/4 < 0, so the paper's (H.1) condition holds; eta is constant 2, which solves the Riccati
equation with eta_T = c_g), a solution of (5.1) shown to satisfy SolvesMVFBSDE, and the family
K = 3, xmin = xmax = 0, all yhat weights -5, all zhat weights 0, independent of N. The
degenerate domain [0,0] is outside the paper's evident xmin < xmax, but the indicator basis
sums to 1 on R for any domain, so yhat = -5 and zhat = 0 are produced equally by any
non-degenerate domain with the same weights: the numerical solution is a legitimate output of
form (5.3) (my argument; Lean does not state it). It falsifies the second conjunct (rhs <= lhs
+ C/N^2) for every C. This agrees with my expectation that the cross term is of order N^{-1}.
So the refutation is of the printed sentence in its weakest reading, not of a straw man.

Verdict: faithful with representation choices (coverage full, basis direct).

Witness: —
Verdict: faithful with representation choices — Representation choices in spec lq_true_error and why each is harmless:
1. Z_{t_i} on the left is written sigma * eta_{t_i}: the paper states Z_t = sigma eta_t for all
   t; a pointwise value of an Ito integrand is not otherwise determined. Pointwise reading kept.
2. Family class restricted to deterministic weights and one domain [xmin, xmax] for all N:
   restricts a universal quantifier, so the proposition is weaker than the printed claim and
   its refutation refutes the printed claim a fortiori. The paper calls the weights
   deterministic and speaks of "a chosen computational domain".
3. c_g, xmin, xmax unconstrained, no monotonicity hypothesis: widens the universal claim; the
   refutation instance (c_g = 2, monotone parameters, domain degenerate but producing the same
   numerical solution as any non-degenerate domain with equal weights) lies in the paper's
   setting.
4. Values in [0, infinity] (lintegrals, sup, sums): finite in the refuting instance.

Coverage (recorded with the verdict): every clause, in one Lean statement
Disagreements with the author's review (shown 2026-11-13T00:45:37Z): No author review is recorded. Against the author's account (READINGS rows 69, 75) I disagree on
one point and correct myself on another:
- Row 69 says the family has "arbitrary weights" with C after the family and calls this the
  weakest reading. The family also keeps one computational domain [xmin, xmax] for all N, and
  the weights are deterministic. This narrows the universally quantified family below the
  weakest reading. The direction is harmless for a refutation, since it weakens the refuted
  proposition, but the account should say so.
- The refuting family uses the degenerate domain xmin = xmax = 0. It is equivalent to any
  non-degenerate domain with the same constant weights, because the indicator basis sums to 1.
  The account and the refutation's docstring could say this, so that a reader does not take
  it for a degenerate edge case.
- My reading numbered the Cucker-Smale system (5.6). In source order it is (5.8). This has
  no effect on this unit.
Otherwise I agree.
