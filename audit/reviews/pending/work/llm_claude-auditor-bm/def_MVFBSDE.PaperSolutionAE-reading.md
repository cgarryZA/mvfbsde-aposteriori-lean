# Reading: the paper's solution of the continuous MV-FBSDE (eq. fbsde_conts_intro), Section 4

This is my interpretation of the printed text (arXiv v3; line numbers of the LaTeX).

## What the paper prints
- Equation (1.1) (fbsde_conts_intro, l.354): "for all t in [0,T]",
  X_t = xi_0 + int_0^t b(s,X_s,Y_s,Z_s,P_{(X_s,Y_s,Z_s)}) ds + int_0^t sigma(...) dW_s,
  Y_t = g(X_T,P_{X_T}) + int_t^T f(s,...,P_{(X_s,Y_s,Z_s)}) ds - int_t^T Z_s dW_s.
  By the standing convention (l.742) equalities hold P-almost surely; read literally:
  for every t in [0,T], P-a.s. (not "a.e. t").
- Section 4 setting (l.2366-2407): W a d-dim Brownian motion, F the augmented filtration of W
  and an independent F_0; generator (b,sigma,f,g) satisfies (H.1). Then (1.1) "admits a unique
  triple (X,Y,Z) in M^2(0,T; R^n x R^m x R^{m x d})". The later statements (Prop 4.1, Thm 4.2,
  Cor 4.3, Lemma A.3) say "Let (X,Y,Z) in M^2 be the solution to (1.1)".
- M^2(0,T;R^n) (l.806): "the space of all F-adapted R^n-valued square integrable process".
  The sense of "square integrable" is NOT printed. Readings: (a) E int_0^T |X_t|^2 dt < inf
  (the convention of the cited Bensoussan et al. and Peng-Wu; usual with progressive
  measurability); (b) sup_t E|X_t|^2 < inf / E|X_t|^2 < inf for each t; (c) E sup_t |X_t|^2.
  The paper uses M^2 also for the discrete solutions and the piecewise-constant martingale W,
  so it is a generic name. Adapted vs progressively measurable: only "adapted" printed.
- Coefficients (H.1, l.921-928): b, sigma, f are measurable maps on
  Omega x [0,T] x R^n x R^m x R^{mxd} x P_2(R^{n+m+md}); g on Omega x R^n x P_2(R^n). They are
  defined only on P_2 laws. Adaptedness of the coefficients: project convention, standing.
  (H.1)(3): b(.,.,0,delta_0) etc in M^2, g(.,0,delta_0) in L^2(F_T); xi_0 in L^2(F_0).

## What a solution must be (my reading)
A triple (X,Y,Z) of processes on [0,T] with values R^n, R^m, R^{mxd}, F-adapted, each in M^2
(square integrable in an unprinted sense), such that for every t in [0,T], P-a.s., both
equations of (1.1) hold, where:
- the laws P_{(X_s,Y_s,Z_s)} must lie in P_2 for the coefficients to be evaluated (at least
  for a.e. s, since only ds-integrals of them occur); P_{X_T} must lie in P_2(R^n);
- int ... ds is a pathwise Lebesgue integral (needs a.s. integrability of the integrand on
  [0,T]); int ... dW is the Ito integral of a progressively measurable (or adapted measurable)
  integrand that is a.s. square integrable in time (or in L^2(dt x dP));
- the paper states none of these integrability/measurability side conditions; they are what
  is needed for (1.1) to make sense, and for a triple in M^2 under (H.1) they follow from
  Lipschitz + linear growth IF M^2 is read as E int |.|^2 dt < inf and the laws are in P_2.
- The proofs use: X and Y at every time t (R_pi takes max over t of E|X_t-X_i|^2,
  E|Y_t-Y_i|^2: needs second moments of X_t, Y_t at every t); laws P_{Theta_t} at grid times
  and Ito isometry on subintervals; Z only through dt-integrals (Zbar_i, R_pi).
- Edge: Z_t at a single time is not determined by (1.1) (Z only in dt x dP sense), yet the
  law P_{(X_t,Y_t,Z_t)} at a fixed t appears in the coefficient; for the ds-integral only a.e.
  s matters. At times where the law has no second moment the coefficient is undefined in the
  paper; the paper is silent.
- Uniqueness ("the solution") is a separate claim of the paper (l.2407), not part of the notion.
- (H.2) is not part of the notion of a solution.
## Ambiguities to check in the Lean
1. Every t (paper) vs a.e. t.  2. Sense of square integrability. 3. Adapted vs progressive.
4. How undefined coefficient values (law not in P_2) are handled. 5. Extra integrability
conditions asked at every time vs a.e.
