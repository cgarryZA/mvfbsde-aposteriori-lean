# Reading: Proposition 2.1 (arXiv v3; journal Proposition 2.4), stability estimate

This is my interpretation of the printed text.

## Statement
Fix the setting (common section) and a generator (b, sigma, f, g) satisfying (H.1) (all three
items, plus adaptedness by the owner's convention), with constants G, alpha, beta_1, beta_2, L.
Then there exist N_0 in N and C > 0 such that for all
- N >= N_0, lambda_0 in [0,1];
- every (X,Y,Z,M) in S_N solving (2.3) on pi_N with lambda = lambda_0, generator (b,sigma,f,g),
  and SOME data (phi, psi, gamma) in M^2, eta in L^2(F_T; R^m), xi_0 in L^2(F_0; R^n);
- every (Xb,Yb,Zb,Mb) in S_N solving (2.3) on pi_N with the same lambda_0, ANOTHER generator
  (bb, sigmab, fb, gb) satisfying only (H.1)(3) (integrability; by the convention also adapted;
  no monotonicity, no Lipschitz), and some data (phib, psib, gammab), etab, xib_0 (read: R^n);

the estimate holds:
 max_{i in 0..N} ( E|X_i - Xb_i|^2 + E|Y_i - Yb_i|^2 ) + sum_{i<N} E|Z_i - Zb_i|^2 tau_N
   + E|M_N - Mb_N|^2
 <= C { E|xi_0 - xib_0|^2 + E| lambda_0 (g(Xb_N, Law Xb_N) - gb(Xb_N, Law Xb_N)) + eta - etab |^2
   + sum_{i<N} ( E| lambda_0 (f - fb)(t_i, Thetab_i, Law Thetab_i) + gamma_i - gammab_i |^2 tau_N
               + E| DRIFT_i |^2 tau_N
               + E| lambda_0 (sigma - sigmab)(t_i, Thetab_i, Law Thetab_i) + psi_i - psib_i |^2 tau_N ) }.
All coefficient differences are evaluated at the barred solution Thetab_i = (Xb_i, Yb_i, Zb_i).

## Quantifiers and dependence
- N_0 and C come after the generator (and the fixed setting: space, filtration, n, m, d, T, W).
  They come before N, lambda_0, both solutions, both data sets and the second generator: so they
  must be uniform over the second generator and all data. The statement prints nothing on what
  N_0 and C depend on. Outside the statement: the proof says the generic C depends only on the
  constants of (H.1), N_0 is fixed by K_1 (depending on T, L) and K_2 (constants of (H.1));
  Remark 3.1 (rmk:constant_dependence) says, for Theorem 3.2 (reliability)'s constant and "by examining the
  proofs of Proposition 2.1 and Theorem 3.2 (reliability)", that C depends on T, alpha, beta_1, beta_2, L,
  the spectral norms of G and of its one-sided inverse, and not explicitly on m, n, d; the
  proof of Proposition 2.4 cites Prop 2.1 with "C > 0 depending only on constants in (H.1)".
  So: a formal statement whose N_0 and C come after the generator matches the printed sentence;
  one with N_0, C chosen before d, the space, W, the generator (as functions of the constants
  only) claims more than Proposition 2.1 prints (it is the dependence claim of Remark 3.1 / the
  proof of Prop 2.4), which the proofs support.
- W: per grid (see common). Whether N_0, C may depend on the family (W^N): the printed statement
  allows it (W is fixed before); uniformity over W is more than printed but supported by the proof.

## The drift term (the parenthesis)
arXiv v3 prints for the drift term `| lambda_0( b(...) - bb(...) + phi_i - phib_i |^2` with the
parenthesis opened after lambda_0 and never closed. The journal closes it after phib_i:
`| lambda_0( b - bb + phi_i - phib_i ) |^2`. Two readings:
- (A) DRIFT_i = lambda_0 (b - bb)(t_i, Thetab_i, Law) + phi_i - phib_i, parallel to the f,
  sigma and g terms and to what the proof (eq. deltaX_stab, Lemma A.2) uses. Intended reading.
- (B, journal literal) DRIFT_i = lambda_0 ( (b - bb)(...) + phi_i - phib_i ).
Reading (B) is FALSE: take lambda_0 = 0; then (2.3) does not involve the generator; take
bb = b, identical data except phi != phib at some i (e.g. phib = phi + a nonzero constant
vector at index 0); both equations have solutions in S_N (Lemma 2.3, any N); the RHS is
C * 0 = 0 under (B), while the two solutions cannot coincide at grid times (the forward equation
would force (phi_0 - phib_0) tau_N = 0), so the LHS is > 0. Also for small lambda_0 > 0 with
fixed C it fails by scaling. The arXiv text, read literally, is ill-formed (unbalanced); its
natural completion parallel to the other three lines is (A). The CLAUDE.md of the project
(which I was told to follow) says the claim has a clause for each printing; a faithful
formalisation states (A) as the claim and, if it treats (B), refutes it.

## Other details
- The LHS max is over i in {0, ..., N} (cal N), includes i = 0 and i = N.
- E|M_N - Mb_N|^2 only at the terminal index.
- Thetab_i is defined for i < N; the g term uses Xb_N.
- Expectations of squared norms of possibly non-integrable quantities: since the second
  generator has no Lipschitz condition, (f - fb)(t_i, Thetab_i, ...) need not be square
  integrable; then the paper's RHS is +infinity and the inequality holds trivially. A formal
  version that totalises a non-integrable expectation to 0 would claim more.
- No a.s. qualifiers in the estimate (all deterministic numbers).
- Norms: Euclidean for vectors, Frobenius for matrices (Z, sigma).
