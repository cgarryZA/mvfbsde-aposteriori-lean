# Comparison: Theorem 3.1 with adapted coefficients

Hypotheses: Lipschitz (H.1(2)) with constant L, measurability (the preamble of (H.1)),
adaptedness (the declared correction), T > 0, positive dimensions, a driving martingale W
for the grid, an approximation in S_N, a solution. No monotonicity or integrability: as
printed. xi_0 is not assumed in L^2(F_0); it is a.e. equal to X^pi_0, which is, so nothing
is lost.
Constant: exists C > 0 after T and L only, before the dimensions, the probability space,
the filtration, xi_0, the generator, N, W, the approximation and the solution: exactly
"depending only on T and L", in its strong (dimension-uniform) reading.
N: every N >= 1, no threshold: as printed.
Conclusion: E_pi / C <= error, the printed inequality. (No integrability at zero is assumed,
but the estimator's residuals equal the differences A_i, B_i a.s. when u solves the scheme,
so no infinite value is forced by the formalisation.)
Correction: adaptedness is the only addition I find relative to the printed statement; it
is the owner's standing assumption, used by the printed proof.
Verdict: faithful to the correction. Coverage full, basis direct.
## Shared objects (checked against my locked reading; same definitions in every unit)

Matches:
- estimator / estimatorOn: four terms, each a lintegral of a squared norm; maxima over i < N
  of expectations (expectation inside the max); sums j in Iic i = {0..i}; the M-term is
  M_{i+1}; coefficients at (t_j, Th_j, law of Th_j) with Th_j = (X_j, Y_j, Z_j); g at
  (X_N, law X_N). This is (3.1) as printed (not the E-less typo of (3.2)/(3.4)).
- errorSq / errorSqOn: sup over i in {0..N} of (E|dX_i|^2 + E|dY_i|^2), plus
  sum_{i<N} E|dZ_i|^2 tau (tau_i on a partition), plus E|dM_N|^2.
- InSN / InSNOn: X, Y, Z, M adapted to F_{t_i} and square integrable at each index,
  M_0 = 0 a.s., M a grid martingale, M W^* a grid martingale (strong orthogonality as in
  the footnote of Definition 2.1).
- IsDrivingMartingale(On): W adapted, L^2, martingale, E_i[dW dW^*] = tau I_d a.s.
- IsSolution(On) = InSN and the scheme (2.1) a.s. at each step, X_0 = xi_0, Y_N = g(X_N, law).
- LipschitzH1: L >= 0, a.s. in omega, all t in [0,T], (theta, mu) with mu in P_2,
  |theta_1 - theta_2| + W_2 (W_2 defined as inf over couplings of (E|x-y|^2)^(1/2), the
  exponent being the real 1/2 per the Lean source).
- AssumptionH1 (where used): measurability; monotonicity with rank G = min(m,n), the sign
  and positivity conditions on alpha, beta_1, beta_2 exactly as printed, the two
  inequalities in expectation over all L^2(F) triples, G^* acting on dY and on dZ, G on dX;
  Lipschitz; integrability (xi_0 in L^2(F_0), coefficients at (0, delta_0) in L^2(F_t)).
- Quantifier order: the constant follows the data it may depend on and precedes N, W and
  the approximation; the solution is universally quantified ("for every solution"), which
  is the faithful reading of "where ... is (a/the) solution" and asserts no existence.

Representation choices (harmless, recorded so the maintainer can see them):
1. Processes are grid-indexed families (Z on i < N) instead of piecewise-constant
   processes on [0,T]; only grid values enter the paper's statements.
2. Values in [0, infinity] (lintegral); the inequalities are read in [0, infinity]; the
   division estimator / C has C > 0, so the totalised cases x/0 do not arise; an infinite
   side keeps the meaning the paper's inequality has.
3. The filtration is any real-indexed filtration, not assumed complete or right-continuous:
   more general than the paper.
4. Measurability of the generator is required only for each fixed (t, mu), jointly in
   (omega, theta): weaker than the paper's joint measurability in all arguments.
5. Adaptedness (owner's convention, not printed) is F_t (x) Borel joint measurability in
   (omega, theta) for each t in [0,T] and mu in P_2 (g: F_T). My locked reading was the
   per-theta version. Under the paper's complete filtration and a.s. Lipschitz continuity in
   theta, a per-theta adapted generator can be modified on one P-null set (in F_0 by
   completeness) to a jointly measurable one; the modification changes no expectation,
   law or a.s. equation, so the theorems for the two readings are equivalent on the
   paper's instances.
6. W is quantified per N (a discrete martingale for each grid), with constants uniform over
   W: at least as general as a single W.
7. The integrability "b(.,.,0,delta_0) in M^2(0,T)" is formalised as L^2(F_t) at every
   t in [0,T]: the per-time reading (no uniform bound in t), which is what the discrete
   scheme needs at grid times.
8. The "P-a.s. omega" qualifier in front of the monotonicity inequalities (which are between
   expectations) is dropped; Bochner integrals there are of integrable functions under
   measurability + Lipschitz + integrability at 0, so Lean's totalisation does not act.
