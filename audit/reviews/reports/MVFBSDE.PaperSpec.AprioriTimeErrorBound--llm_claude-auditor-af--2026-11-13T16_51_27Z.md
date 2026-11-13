### RSZ:lemma:a_prior_time_error: MVFBSDE.PaperSpec.AprioriTimeErrorBound
Pins: manuscript RSZ 2007.07731v3; project 594e7dcfeb16374b52c1e42d9fc5de93e519d5bf; hash 529ff797b91225a04725957423aa3683 (pl-fp-v1:87e877a45f4c1cce1de965765a04a5999d60f3d7b9c80b44acc5fb32ea547610); source —
Reviewer: llm:claude-auditor-af (model, claude-auditor-af, self-declared); 2026-11-13T16:51:27Z; same model family as the author: unknown
Phase 1 specification (locked 2026-11-13T16:50:12Z):
# Reading (my interpretation): the inequality of Lemma A.3 (arXiv v3, tex lines 5429-5490)

The unit is a definition named after the inequality, so I expect a predicate that states the
displayed inequality for given data; the hypotheses of the lemma (H.1, H.4, solutions, the
quantifier "for all eps1, eps2 > 0, with C depending only on eps1, eps2 and the H.1
constants") belong to the claim, not to this definition. If the definition also carries
quantifiers, they must match those below.

Data entering the inequality:
- N >= 1 natural, tau = tau_N = T/N > 0, grid t_i = i*tau, indices i in {0,...,N}.
- Constants alpha, beta1, beta2 >= 0 and full-rank G in R^{m x n} from H.1(1).
- eps1, eps2 > 0; constant C (>= 0 implicitly; "a constant").
- omegabar(tau_N)^2 where omegabar is the H.4 modulus (values in [0, infinity]; finite in
  practice at tau_N is not stated -- a value infinity would make the bound trivial).
- R_pi(X,Y,Z) of (2.? eq:L2_Regularity_proj): max over i<N, max over t in [t_i,t_{i+1}] of
  E|X_t - X_i|^2 + E|Y_t - Y_i|^2, plus sum_{i<N} E int_{t_i}^{t_{i+1}} |Z_t - Zbar_i|^2 dt.
  (Its own definition is another unit; here it enters only as a nonnegative real.)
- Errors: dX_i = X_{t_i} - X^pi_i in R^n (i = 0..N), dY_i = Y_{t_i} - Y^pi_i in R^m,
  dZ_i = Zbar_i - Z^pi_i in R^{m x d} (i = 0..N-1), Zbar_i = (1/tau) E[ int_{t_i}^{t_{i+1}} Z_s ds | F_{t_i} ].
- M^pi_N in R^m, the terminal value of the orthogonal martingale.

Norms: Euclidean on vectors, Frobenius (trace inner product) on matrices. G^* = transpose.
G dX in R^m; G^* dY in R^n; G^* dZ in R^{n x d} (matrix product).

Inequality (all expectations of squared norms):
LHS = alpha E|G dX_N|^2 + sum_{i=0}^{N-1} E[ beta2 |G dX_i|^2 + beta1 (|G^* dY_i|^2 + |G^* dZ_i|^2) ] tau
RHS = sum_{i=0}^{N-1} E[ eps1 (|dY_i|^2 + |dZ_i|^2) + eps2 |dX_i|^2 ] tau
      + C ( omegabar(tau)^2 + R_pi(X,Y,Z) )
      + C tau^{1/2} ( sum_{i=0}^{N-1} E[ |dX_i|^2 + |dY_i|^2 + |dZ_i|^2 ] tau + E|M^pi_N|^2 ).
LHS <= RHS.

Points to check:
- sum ranges 0..N-1 everywhere; dX_N only on the LHS with alpha; no dY_N, dZ_N terms.
- eps1 multiplies Y and Z, eps2 multiplies X (not swapped); beta1 with Y,Z via G^*, beta2 with X via G.
- tau factor applies to the whole sum (equivalently to each term); tau^{1/2} multiplies the
  bracket including E|M^pi_N|^2.
- Same C in both C-terms.
- omegabar squared, at tau_N.
- Expectations: integrability. If Lean uses Bochner integrals of non-integrable functions
  (value 0) that would change meaning; for elements of M^2 / S_N they are integrable, so this is
  a representation matter if hypotheses guarantee integrability.
- omegabar takes values in [0, infinity]: a Lean real-valued modulus is a mild narrowing
  (harmless only if stated); ENNReal truncation to real would be problematic.

Comparison (verdict recorded 2026-11-13T16:51:02Z):
# Comparison: def AprioriTimeErrorBound vs the inequality of Lemma A.3 (arXiv v3)

The definition is a predicate in the data (P, filtration, T, N, G, alpha, beta1, beta2,
eps1, eps2, C, a modulus rho : [0,inf] -> [0,inf], X, Y, Z, u = (X^pi, Y^pi, Z^pi, M^pi)).
It states the displayed inequality only; hypotheses and quantifiers are the claim's.

Term-by-term match with my locked reading:
- tau = T/N; t_i = i*tau; dX_i = X(t_i) - X^pi_i and dY_i likewise for i in Fin (N+1);
  dZ_i = Zbar_i - Z^pi_i for i in Fin N, Zbar_i = tau^{-1} E[ int over [t_i,t_{i+1}] Z_s ds | F_{t_i} ].
- LHS: alpha E|G dX_N|^2 (Fin.last N) + sum_{i<N} E[beta2 |G dX_i|^2 + beta1(|G^T dY_i|^2
  + |G^T dZ_i|^2)] tau. G acts by toEuclideanLin; G^T on dZ by matrix product (n x m)(m x d).
- RHS: sum_{i<N} E[eps1(|dY_i|^2+|dZ_i|^2) + eps2|dX_i|^2] tau + C(rho(tau)^2 + R_pi)
  + C sqrt(tau)(sum_{i<N} E[|dX_i|^2+|dY_i|^2+|dZ_i|^2] tau + E|M^pi_N|^2).
  Coefficient placement (eps1 on Y,Z; eps2 on X; beta1/beta2; the same C twice; tau^{1/2}
  covering the M term) all match. Index ranges match; no dY_N, dZ_N terms, dX_N only with alpha.
- Norms: Vec k = EuclideanSpace (Euclidean norm); Mat k l = EuclideanSpace over Fin k x Fin l
  (Frobenius, i.e. the trace inner product norm of the paper).
- R_pi (pathRegularity): sup over i<N and t in [t_i,t_{i+1}] of E|X_t-X_i|^2 + E|Y_t-Y_i|^2,
  plus sum_{i<N} E int_{t_i}^{t_{i+1}} |Z_t - Zbar_i|^2 dt (Tonelli order irrelevant).
  Paper's max is a sup in Lean: equal whenever the max exists.
- omegabar(tau_N)^2: rho (ofReal tau) ^ 2 in [0,inf], matching the paper's codomain [0,inf].

Representation choices (see detail): the inequality is stated in ENNReal (lintegrals of
extended norms, ofReal of the real coefficients); real coefficients are clipped at 0 by
ofReal; Zbar uses Mathlib's Bochner integral and conditional expectation (totalised at 0,
defined a.e.); the paper's max is a supremum.

No discrepancy in the inequality itself. Verdict: faithful with representation choices.

Witness: —
Verdict: faithful with representation choices — # Representation choices

1. ENNReal-valued inequality. Every term is a nonnegative quantity (expectation of a squared
   norm, times a nonnegative coefficient). The paper's quantities are finite under its
   hypotheses (all processes in M^2 / S_N), and for finite nonnegative reals the ENNReal
   inequality is equivalent to the real one; sums and products of nonnegative terms have no
   cancellation, so nothing is lost. Where a term is infinite the paper's display is either
   meaningless or trivially true; the ENNReal reading is the natural extension. Harmless.
2. ENNReal.ofReal on alpha, beta1, beta2, eps1, eps2, C, tau, sqrt(tau). H.1 gives
   alpha, beta1, beta2 >= 0 and the lemma takes eps1, eps2 > 0, tau = T/N > 0, so the clip
   does nothing in the paper's range. For C, which the claim quantifies existentially, a
   negative C clips to 0; the existence of some C is unchanged (any C that works can be
   raised, and C = 0 is a legitimate instance). Harmless for this predicate; whether the claim
   constrains C correctly is the claim's review.
3. Zbar via Mathlib's Bochner integral over Icc and conditional expectation. The Bochner
   integral returns 0 on non-integrable integrands and the conditional expectation is a chosen
   a.e. representative. For Z in M^2 (jointly measurable, square integrable) the time integral
   is integrable for a.e. omega and the result is in L^1, so Zbar agrees a.e. with the paper's;
   Zbar only enters through lintegrals over omega, so the a.e. choice does not matter. The
   closed vs half-open interval is a null set in time. Harmless given the claim's hypotheses
   on Z (to be checked in the claim's review).
4. max in R_pi as iSup. Equal to the paper's max whenever the max is attained, and the
   natural meaning otherwise.
5. Modulus as ENNReal -> ENNReal: the paper's omegabar maps [0,inf] to [0,inf]; identical.

Coverage (recorded with the verdict): every clause, in one Lean statement
Disagreements with the author's review (shown 2026-11-13T16:51:02Z): none. The author recorded no review of this unit and audit/READINGS.md has no entry for it. Notes for the claim's review (not disagreements): C is clipped by ENNReal.ofReal, and Zbar relies on Bochner totalisation, so the claim must give Z joint measurability and square integrability; N = 0 makes tau = 0 and should be excluded by the claim.
