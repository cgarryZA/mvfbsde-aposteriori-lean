# Comparison: spec moc_bwd_imp_literal_adapted vs Proposition 2.4

Form: PRINTED (LiteralInSN, conditions on [0,T]), adapted coefficients.
Quantifiers: setting, generator, H1, adapted, forall family of continuous-time drivers W N for
EVERY N >= 1 -> EXISTS N_0 >= 1, forall N >= N_0, forall lambda_0 in [0,1),
wellposed_lit(lambda_0, N) -> EXISTS c_0 in (0,1), forall lambda~ ..., wellposed_lit(lambda~, N).

Differences:
1. c_0 after N and lambda_0 (R3): the "depending only on the constants"/"independent of lambda_0"
   uniformity is lost (as in the base grid unit).
2. N_0 existential, not Proposition 2.1's: cases N between the thresholds lost.
3. Added hypothesis: a continuous-time driver for every N >= 1. Prop 2.4 concerns ONE N with the
   setting's driver for that N. The settings in which the printed (literal) well-posedness
   hypothesis can hold at all are of the kind where information arrives only at grid times of
   that N (e.g. a filtration constant on each cell, a W that jumps at grid times), since every
   increment of M must be orthogonal to F_{t_{i+1}-}. Requiring drivers for all N forces
   non-degenerate information strictly inside every cell, and my sketch (reading file and here:
   every F_{t_{i+1}-}-measurable variable must be affine in the left-limit increment of W given
   F_{t_i}; finer drivers then force their increments to be F_{t_i+}-measurable, contradicting the
   covariance condition under right-continuity) suggests that under the paper's usual conditions
   the lambda_0 hypothesis can then never hold, making the Lean statement vacuous on exactly the
   settings the paper intends; it may have content only through filtrations that are not
   right-continuous, which the Lean admits and the paper excludes. I did not complete this
   argument rigorously.
4. Broader: usual conditions dropped.
Verdict: mismatched (coverage changed): weakened quantifiers, a detached threshold and an added
hypothesis that likely removes all non-vacuous in-scope instances.
Common to the Proposition 2.4 units: lambda_0 in [0,1) (Ico) ✓; the well-posedness hypothesis at
lambda_0 is, for every admissible source, existence AND uniqueness in S_N ✓; xi_0 fixed ✓;
c_0 in (0,1) (Ioo) ✓; lambda~ in [lambda_0, lambda_0 + c_0] cap [0,1] ✓; conclusion existence
AND uniqueness for every admissible source ✓; G, beta_1, beta_2 those of H1(1) ✓.
Grid-form units: InSN with grid-time martingale and orthogonality = the declared correction;
the driver is quantified per N, after N_0, as a grid driver (grid martingale with the
covariance condition): broader than the paper's continuous-time W, and N_0 uniform over
drivers. Vacuity: the lambda_0 hypothesis is satisfiable in the grid space (lambda_0 = 0 by a
grid version of Lemma 2.3 plus Corollary 2.2), so no unit is vacuous through it.
### Items checked that are common to the units (my comparison)

- Grid, step size: gridTime k = k * (T/N), N >= 1; Fin N for i < N, Fin (N+1) for i <= N. Match.
- SolvesLambda: forward, backward, initial and terminal equations of (2.6) term by term, with
  G^* as G.transpose, (1-lam) beta_1 (-G^* Y_i), (1-lam) beta_1 (-G^* Z_i) (n x d), (1-lam) beta_2 G X_i,
  (1-lam) G X_N + lam g(X_N, Law X_N) + eta; Theta_i = (X_i, Y_i, Z_i), law = pushforward.
  Match. SolvesScheme is (2.1) term by term. Match.
- Sources: grid values phi_i, psi_i, gamma_i in L^2(F_{t_i}), eta in L^2(F_T). Only grid values
  of the paper's M^2 sources enter the system, and every grid family is the grid values of a
  cell-constant M^2 process, so this is a harmless representation.
- AssumptionH1: constants conditions (full rank as rank = min m n, alpha, beta signs and the
  m<n / m>n cases), monotonicity inequality and terminal inequality as Bochner integrals over all
  L^2 triples (integrands are integrable under the other parts of H1: measurability of
  (omega,theta) maps, a.e. Lipschitz, L^2 at zero), Lipschitz with W_2 on P_2 (laws of L^2
  variables are in P_2, so values of the coefficients off P_2 never matter), integrability at
  (0, delta_0) for every t in [0,T] in L^2(F_t) (the paper's "M^2" read pointwise in t, which is
  what the scheme needs at grid times), xi_0 in L^2(F_0). The paper's meaningless "for P-a.s.
  omega" in (H.1)(1) is dropped. Measurability asked jointly in (omega, theta) for each fixed
  (t, mu): weaker than joint measurability in all arguments (broadens, harmless).
  IsAdapted: F_t (x) Borel measurability for each t and mu in P_2, g with F_T: the declared
  convention. Match.
- Probability space and filtration: Lean takes any probability space and any filtration indexed
  by R; the paper assumes P complete and F complete and right-continuous. Lean is broader here.
- Uniqueness: Tuple.AEEq = a.s. equality of every grid value; S_N elements are cell-constant, so
  this is equality of the processes on [0,T]. Match.
- No totalised operation can matter: T/N with N >= 1; W_2's toReal only on P_2 laws.
