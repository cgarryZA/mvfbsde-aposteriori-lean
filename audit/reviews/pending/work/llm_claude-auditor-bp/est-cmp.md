Comparison of `MVFBSDE.introEstimator` with display (1.2) of the Introduction.

Matches, term by term:
- Term 1: meanSq P (X 0 - xi0) = E|Xh_0 - xi_0|^2.
- Term 2: meanSq P (Y (last N) - g(omega, X (last N), law X(last N))) = E|Yh_T - g(Xh_T, Law Xh_T)|^2, with
  the law of X_T alone on R^n and g random (omega argument), as (H.1) allows.
- Term 3: sup over i : Fin N (i = 0..N-1) of E| X_{i+1} - X_0 - sum_{j in Iic i} ((t_{j+1}-t_j) b(t_j, Th_j,
  Law Th_j) + sigma(t_j, Th_j, Law Th_j) Delta W_j) |^2. Index ranges (j = 0..i, i = 0..N-1), the general
  grid steps Delta_j = t_{j+1} - t_j, sign, and matrix-vector product are as printed. Th_j is the triple
  (X_{t_j}, Y_{t_j}, Z_j) in R^{n+m+md} (Euclidean, so Frobenius on the Z block) and the law is the JOINT law
  (Measure.map of the triple).
- Term 4: sup over i of E| Y_{i+1} - Y_0 + sum_{j<=i} ((t_{j+1}-t_j) f(...) - Z_j Delta W_j) |^2; signs as
  printed; NO martingale term, as in (1.2) (it is (3.1) with Mh = 0, which the paper says is the reduction;
  `Tuple.ofTriple` sets M = 0 only to reuse Th, M does not enter).
- Max sits outside the expectation (supremum of expectations), each term has its own expectation; the four
  terms are summed.
- Delta W_j = W_{t_{j+1}} - W_{t_j} from grid values of W.

Representation choices (detail file): value in [0, infinity] via lower Lebesgue integrals (no totalisation
to 0 of a non-integrable expectation: a non-square-integrable residual gives +infinity, the paper's value);
grid as an arbitrary function t : Fin (N+1) -> R (the claims constrain it); Z indexed by Fin N (Z_{t_N} is
never used in (1.2)); for N = 0 the suprema over the empty set are 0 (the paper needs N >= 1); law is
Measure.map (a non-measurable variable would get the zero measure; inputs in the claims are measurable).

The numerical displays (errorEstimate, cs_terminal, cs_terminal_3d) reuse the symbol for simplified or
different losses; they are claims about the estimator, not definitions of it, so they are not compared here.
Difference to Section 3's (3.1): no Mh term and general Delta_j - correct for (1.2).
