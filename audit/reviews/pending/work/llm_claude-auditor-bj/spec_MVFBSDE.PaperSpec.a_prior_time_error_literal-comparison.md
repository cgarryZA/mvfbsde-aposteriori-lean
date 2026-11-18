# Comparison: spec:MVFBSDE.PaperSpec.a_prior_time_error_literal

## Lemma A.3: what matches

- Setting `BrownianSetting`: a d-dimensional Brownian motion, an initial sigma-algebra
  independent of it, filtration = augmentation by P-null sets of the right-continuous version of
  F_0 v sigma(W_s, s <= t): Section 4's setting (l.2373ff). One Brownian W serves every grid
  (`S.W`, `S.gridW T N`), as the paper's Section 4 fixes it. The probability space is not
  required complete; adding null sets to all sigma-algebras changes none of the objects here
  (laws, martingale properties, adaptedness, conditional expectations a.s.): harmless.
- (H.1) `AssumptionH1` with constants G, alpha, beta1, beta2, L and xi_0; (H.2) `TimeRegularity`
  with rho : [0,oo] -> [0,oo] monotone, rho 0 = 0, continuous at 0, the bound a.s. for all
  t, s, theta, mu in P_2, for b, sigma, f: as printed ("increasing" read as non-decreasing).
- (X, Y, Z): any solution of (1.1) in the sense `SolvesMVFBSDE` (X, Y adapted, jointly
  measurable, E int |.|^2 dt < oo; Z and sigma(Theta) progressively measurable Ito integrands;
  b, f pathwise integrable; the forward and backward equations a.s. for each t). The paper says
  "the solution" in M^2 without defining the notion; this is a fair rendering, and taking every
  solution is at least as strong as taking the unique one. Under (H.1)-(H.2) such a solution has
  X_t, Y_t in L^2 for every t (sup_t |b(t,0,delta_0)| is controlled through rho), so the dt reading
  of M^2 loses nothing.
- N >= 1 arbitrary (no largeness), Zbar_i = tau^{-1} E[int_{t_i}^{t_{i+1}} Z ds | F_{t_i}] (`zBar`;
  the integrand is in L^2, so the conditional expectation is the paper's); the cadlag extension of
  Zbar only enters through its grid values.
- Scheme solution: any (Xp, Yp, Zp, Mp) in S_N read on the whole interval (`LiteralInSN` with the
  Brownian W and the augmented filtration) solving (2.1) (`SolvesScheme`, same generator, same
  xi_0, the Brownian grid increments). In this filtration the literal reading forces Mp = 0;
  that is the literal paper, and it makes the lemma weaker (fewer scheme solutions), so it is a
  fair target for a refutation.
- dX_i = X_{t_i} - Xp_i, dY_i = Y_{t_i} - Yp_i, dZ_i = Zbar_i - Zp_i. Inequality
  (`AprioriTimeErrorBound`), in [0, oo]: alpha E|G dX_N|^2 + sum_{i<N} E[beta2 |G dX_i|^2 +
  beta1 (|G^* dY_i|^2 + |G^* dZ_i|^2)] tau <= sum_{i<N} E[eps1 (|dY_i|^2 + |dZ_i|^2) +
  eps2 |dX_i|^2] tau + C (rho(tau)^2 + R_pi) + C sqrt(tau) (sum_{i<N} E[|dX_i|^2 + |dY_i|^2 +
  |dZ_i|^2] tau + E|Mp_N|^2). Every term, index range and weight as printed. R_pi
  (`pathRegularity`): max over i < N of sup over t in [t_i, t_{i+1}] (lattice sup in [0, oo], so no
  sSup-of-unbounded issue) plus sum of E int |Z_t - Zbar_i|^2 dt: eq. (4.3). rho(tau)^2 may be oo,
  as in the paper.
- Quantifiers: forall n, m >= 1, T > 0, G, alpha, beta1, beta2, L, eps1 > 0, eps2 > 0, exists C > 0,
  forall d >= 1, Omega, P, setting, xi_0, generator with (H.1) for those constants, rho with
  (H.2), N >= 1, (X,Y,Z), scheme solution: the bound. So C depends only on eps1, eps2, T, G, alpha,
  beta1, beta2, L and n, m (the shape of G): the printed "depending only on eps1, eps2 and the
  constants in (H.1)", read with the paper's own list of "the constants in (H.1)" (Remark 3.1:
  T, alpha, beta1, beta2, L, G; C "does not depend explicitly on the dimensions m, n, d").

## The order of the constants
C is chosen before d. My locked reading took "the constants in (H.1)" as T, alpha, beta1, beta2,
G, L (as Remark 3.1 lists them), so on that reading the Lean is the printed claim. But (H.1)
opens with "Let n, m, d in N, T > 0", and a reader may count d among its constants; on that
reading C may depend on d, and the Lean (uniform in d) is stronger. Remark 3.1's statement about
dimensions is made for Theorem 3.1 and extended to Proposition 4.1, not stated for Lemma A.3.
The reading with C depending on d is reasonable and weaker.
C is also uniform in xi_0, in the generator (beyond its constants), in rho, in N and in the
scheme solution: all printed ("only"), and a reading letting C depend on the generator or on rho
would contradict the printed "only", so I do not count it.

## Verdict
Without adaptedness (printed (H.1)). Fair everywhere except the place of d: C is chosen before d,
so the proposition is stronger than the reasonable (weaker) reading in which C may depend on the
dimension d of (H.1). A refutation whose witness exhibits, for some eps1, eps2, a failure with
one fixed d for every C refutes the weaker reading too; this is checkable on the witness, and the
statement is fixed by quantifying d before C. Refutation not valid as stated (coverage changed).

