Unit spec:MVFBSDE.PaperSpec.constant_dependence_literal_adapted. Variant as named in the queue: 'literal_adapted'.
My reading of the printed text follows (the same text for the four variants of this claim;
the variants are judged against it). Under the owner's convention, an '_adapted' unit
should add adaptedness of the coefficients and nothing else; a unit without it is the
printed hypothesis list. 'single' presumably fixes one driver W for every grid; the
other presumably allows one per grid -- I will check which, and judge both against (A1).

# Reading of Remark 3.1 (arXiv v3, line 2137) -- my interpretation

The remark says the constant C of Theorem 3.2 depends on T, alpha, beta_1, beta_2, L of
(H.1), on ||G|| (spectral norm), on ||(G^*G)^{-1}G^*|| if m >= n and on ||(GG^*)^{-1}G|| if
n >= m (both when m = n), and "in particular" not explicitly on m, n, d. The rest (that it
can be seen from the proofs, and similar remarks for Prop. 4.x, Thm 4.x, Cor 4.x) is not part
of this unit's claim, as I read it (the "similar remarks" sentence concerns other statements).

Formal content I take it to assert: a strengthening of Theorem 3.2 in which the choice of C
is uniform: there is a function C(T, alpha, beta_1, beta_2, L, ||G||, the pseudo-inverse
norm(s)) such that, for every problem (any dimensions n, m, d, any probability space and
filtration, any driver W [or family W^N] satisfying the grid condition, any xi_0, any
generator satisfying (H.1) with these constants and this G), Theorem 3.2 holds with that C
(for all sufficiently large N, every approximation in S_N, every solution).
- "depends on" with the list read as exhaustive ("In particular ... does not depend
  explicitly on the dimensions" shows the list is meant as the complete list).
- The remark speaks of C only, not of the threshold N_0: weakest reading lets N_0 depend on
  the whole problem (data, driver), chosen after C. A version that makes N_0 also uniform
  would be stronger than printed.
- C may depend on m vs n regime only through which norms enter; if m = n both norms enter.
  Weakest reading: C may be a function of all listed quantities (both norms where defined).
  It may NOT depend on xi_0, on the integrability size of b(.,.,0,delta_0) etc., or on W.
  Note: if the remark is read literally, C does not depend on the L^2-sizes in (H.1)(3) --
  these are not "constants in (H.1)" anyway.
- Ambiguity (A1) about the driver as in Theorem 3.2: one W for all grids or one per grid;
  under either, C may not depend on it. Order: C first (from the listed constants), then the
  problem including the driver, then N_0, then N, then the tuple and solution.
- Solution space S_N on the whole interval as in Def. 2.1 (as for Theorem 3.2).
- Adapted variants: the same with adaptedness of the coefficients among the hypotheses.

---- Theorem 3.2 reading this depends on ----
# Reading of Theorem 3.2 (arXiv v3, line 2095) -- my interpretation

## Setting (Section 2, lines 735-1130)
- Probability space with complete right-continuous filtration F = (F_t)_{t in [0,T]}, larger
  in general than that of W. Equalities of random quantities are P-a.s.
- Grid pi_N: t_i = i tau_N, tau_N = T/N, index sets cN = {0..N}, cN_{<N} = {0..N-1}.
  Delta U_i = U_{t_{i+1}} - U_{t_i}; U_i = U_{t_i}.
- M^2(0,T;R^k): F-adapted, square-integrable processes on [0,T] (each U_t in L^2).
- W in M^2(0,T;R^d) is "a given (possibly piecewise-constant) martingale" with
  E[Delta W_i Delta W_i^* | F_{t_i}] = tau_N I_d for i in cN_{<N}. The condition is stated
  per N ("For each N, consider ... on pi_N ... W ... satisfying for all i<N").
  Ambiguity (A1): one W for all N, or one W^N per grid. The text supports both:
  * one W: "W=(W_t)_{t in [0,T]} ... is a given martingale" with the grid condition for every N
    (Brownian motion is the example; Section 4 takes W Brownian, one process for all N).
  * one W per grid: "possibly piecewise-constant" and Remark 2.1 (discrete martingales,
    Gauss-Hermite) -- a W piecewise constant on pi_N cannot satisfy the condition on pi_{2N}
    (its increments over half steps would be 0 on half the steps), so a piecewise-constant
    driver must change with N. This is the reading the text's own examples need.
  In either reading W (or the family W^N) is data fixed with the problem, BEFORE the constant
  C and the threshold: "Suppose (H.1) holds. Then there exists C" -- C is chosen after all
  data. Whether C may depend on the family (W^N) is not said by Theorem 3.2 itself; Remark 3.1
  says C depends on the constants of (H.1) and norms of G only (so, not on W). A statement in
  which C and N_0 are chosen after the whole family (W^N)_N is the weakest reasonable reading;
  one where W^N may be chosen after N_0 and C (C uniform over all drivers) is stronger, and is
  what Remark 3.1 suggests. A version with a single W for every grid is a special case of the
  family version (constant family) -- as a positive claim it is weaker (fewer drivers); as a
  refuted claim it is the weaker, hence the fairer, target.
- Generator (b, sigma, f, g): measurable maps Omega x [0,T] x R^n x R^m x R^{m x d} x
  P_2(R^{n+m+md}) -> R^n (resp. R^{n x d}, R^m), and g: Omega x R^n x P_2(R^n) -> R^m.
  Possibly random. (H.1) does not print adaptedness (e.g. b(., t, x, ...) F_t-measurable);
  only (H.1)(3) puts b(.,.,0,delta_0) etc. in M^2 (adapted at the zero argument) and
  g(.,0,delta_0) in L^2(F_T). The proof of Theorem 3.1 invokes "the adaptedness of
  coefficients". Owner's convention: adaptedness is a standing assumption.
- (H.1)(1) Monotonicity: full-rank G in R^{m x n}; alpha >= 0, beta_1, beta_2 >= 0,
  alpha+beta_1>0, beta_1+beta_2>0; beta_1>0 if m<n; alpha>0 and beta_2>0 if m>n; for a.s.
  omega(sic), all t, all Theta_1, Theta_2 in L^2(F; R^n x R^m x R^{mxd}) the expectation
  inequalities (eq. monotone_b_sigma_f) and the g-inequality. (The "for a.s. omega" sits
  awkwardly with expectations; the expectation form is the operative one.)
- (H.1)(2) Lipschitz with constant L in (theta, mu) with W_2, a.s. omega, all t.
- (H.1)(3) xi_0 in L^2(F_0), b,sigma,f at (0,delta_0) in M^2, g(.,0,delta_0) in L^2(F_T).
- xi_0 is part of the data (in the system's X_0 = xi_0 and in the estimator).
- S_N (Def. 2.1), read on the WHOLE interval: 4-tuples (X,Y,Z,M) in M^2(0,T; ...), "defined
  on pi_N", constant on [t_i, t_{i+1}) for i<N, M_0 = 0, M a martingale (on [0,T], w.r.t. F)
  strongly orthogonal to W, i.e. (M_t W_t^*)_{0<=t<=T} a martingale.
- Solution: an element of S_N satisfying (2.1) at i in cN_{<N} with X_0 = xi_0,
  Y_N = g(X_N, P_{X_N}); law P_{(X_i,Y_i,Z_i)}.

## Estimator E_pi (eq. error_law_exp, line ~1535), for a tuple in S_N, Theta^ = (X^,Y^,Z^):
  E|X^_0 - xi_0|^2 + E|Y^_N - g(X^_N, P_{X^_N})|^2
  + max_{i<N} E| X^_{i+1} - X^_0 - sum_{j=0}^{i} ( b(t_j,Theta^_j,P_{Theta^_j}) tau_N
                                               + sigma(t_j, ...) Delta W_j ) |^2
  + max_{i<N} E| Y^_{i+1} - Y^_0 + sum_{j=0}^{i} ( f(t_j, ...) tau_N - Z^_j Delta W_j )
                - M^_{i+1} |^2.
  The max is OUTSIDE the expectation (max over i of E[...]), the sums run j = 0..i, and M^
  enters as M^_{i+1} (with M^_0 = 0, the same as the sum of its increments). Each squared
  norm is Euclidean (Frobenius for matrices).

## Error (left side)
  max_{i in cN} ( E|X^_i - X^pi_i|^2 + E|Y^_i - Y^pi_i|^2 )        [i = 0..N, max outside E]
  + sum_{i=0}^{N-1} E|Z^_i - Z^pi_i|^2 tau_N + E|M^_N - M^pi_N|^2.

## Claim
Assume (H.1) [and, under the convention, adapted coefficients]. Then there exist C > 0 and
N_0 such that for every N >= N_0, every (X^,Y^,Z^,M^) in S_N, and (X^pi, ...) "the solution"
in S_N of (2.1) on pi_N: error <= C * E_pi.
- Quantifiers: C before N; C independent of N and of the approximation; "sufficiently large
  N" = exists N_0, for all N >= N_0. The threshold (from Prop. 2.1, chosen in its proof from the
  constants of (H.1)) is not printed as a function of anything; weakest reading: N_0 may
  depend on all the data.
- "the solution": presupposes existence and uniqueness (Theorem 2.5 for large N). Weakest
  formal reading: for EVERY solution in S_N (if none exists the claim says nothing for that N).
  A reading that also asserts existence would be stronger and is not printed in this theorem.
- E_pi may be +infinity? No: all terms finite for tuples in S_N under (H.1)(2),(3).
- Constant C > 0 (positivity is printed).

## Points to check against the Lean
max outside E; ranges i in cN for X,Y vs i<N in the estimator; sum to N-1 with tau_N; M at
N only; laws as pushforward measures; Delta W from the given driver; S_N conditions on whole
[0,T] (martingale and orthogonality in continuous time); quantifier order C, N_0, N, tuple;
whether W (or the family) is fixed before C, N_0; adaptedness hypothesis in the _adapted units
and absent in the others; no extra hypotheses (e.g. W Brownian, filtration generated by W).
