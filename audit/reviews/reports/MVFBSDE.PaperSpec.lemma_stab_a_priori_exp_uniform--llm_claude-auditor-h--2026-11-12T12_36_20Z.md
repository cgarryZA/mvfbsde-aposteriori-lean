### RSZ:lemma:stab_a_priori_exp: MVFBSDE.PaperSpec.lemma_stab_a_priori_exp_uniform
Pins: manuscript RSZ 2007.07731v3; project e397a21acb1b446b3b6725451124ad6e59cd8d1f; hash ed839d34f480cba13afa60e755e8caf5 (pl-fp-v1:91408df31b22822e7897f205faa1e1b11005b381db7a9a46d52e7795ae1bdaa1); source source=RSZ:lemma:stab_a_priori_exp@0a468cee533b248a857e517f4a7209dc2b9e748a3100baf98e09c548058ff873
Reviewer: llm:claude-auditor-h (model, claude-auditor-h, self-declared); 2026-11-12T12:36:20Z; same model family as the author: unknown
Phase 1 specification (locked 2026-11-12T12:31:22Z):
# Reading: spec:MVFBSDE.PaperSpec.lemma_stab_a_priori_exp_uniform (Lemma A.2), my interpretation

Clause: the printed claim about what C depends on. Expected shape: for all G, beta1, beta2, L there is C such that for everything else (space, W, T, dimensions consistent with G, alpha, generators satisfying (H.2) with these constants, barred generator, N, lambda_0, data, solutions, eps): LHS <= RHS. No adaptedness condition. C must come before anything other than G, beta1, beta2, L (in particular before d, T, alpha, the space and W).

# Reading of Lemma A.2 (arXiv v3, line 4199), my interpretation

Everything below is my interpretation of the printed text, read with the standing setting of
Sections 1.x (notation, line ~740-830) and 2 (line ~838-1170).

## Standing setting (not repeated in the lemma, but in force)
- A filtered probability space (Omega, F, filtration F = (F_t)_{t in [0,T]}, P), T > 0,
  dimensions n, m, d in N (positive integers).
- W: an R^d-valued martingale in M^2(0,T;R^d) (possibly piecewise constant) with
  E[ Delta W_i (Delta W_i)^* | F_{t_i} ] = tau_N I_d for all i in {0,...,N-1}.
- Grid pi_N: t_i = i tau_N, tau_N = T/N, i in {0,...,N}; U_i means U_{t_i}.
- (In)equalities between random quantities hold P-a.s.; |.| Euclidean / Frobenius norm;
  <z1,z2> = tr(z1^* z2) on matrices.
- M^2(0,T;R^k): F-adapted square-integrable R^k-valued processes. On the grid this is (my
  reading) each U_i F_{t_i}-measurable with E|U_i|^2 < infinity.
- S_N (Definition 2.1): 4-tuples (X,Y,Z,M) in M^2 with values in R^n x R^m x R^{m x d} x R^m,
  defined on pi_N, constant on [t_i,t_{i+1}), M_0 = 0, M a martingale strongly orthogonal to W
  (M W^* is a martingale).
- (H.2) (printed as "Assumption 2" by MachineChecked): b, sigma, f: Omega x [0,T] x R^n x R^m x
  R^{m x d} x P_2(R^{n+m+md}) -> R^n, R^{n x d}, R^m and g: Omega x R^n x P_2(R^n) -> R^m
  measurable, with (1) monotonicity with full-rank G in R^{m x n}, alpha >= 0, beta1, beta2 >= 0,
  alpha+beta1 > 0, beta1+beta2 > 0, beta1 > 0 if m < n, alpha > 0 and beta2 > 0 if m > n;
  (2) Lipschitz with constant L >= 0 in (theta, mu) with W_2; (3) integrability: xi_0 in
  L^2(F_0;R^n), b(.,.,0,delta_0), sigma(.,.,0,delta_0), f(.,.,0,delta_0) in M^2 and
  g(.,0,delta_0) in L^2(F_T;R^m). (H.2) does NOT print that the coefficients are adapted in
  omega (only "measurable"); the proof of Lemma A.2 (line ~4482) invokes "the adaptedness of
  the coefficients".
- The lambda-system (eq:MV-fbsde_exp_lambda, line 1145), for i in {0,...,N-1}:
  Delta X_i = [(1-lam) beta1 (-G^* Y_i) + lam b(t_i,Theta_i,P_{Theta_i}) + phi_i] tau_N
            + [(1-lam) beta1 (-G^* Z_i) + lam sigma(t_i,Theta_i,P_{Theta_i}) + psi_i] Delta W_i,
  Delta Y_i = -[(1-lam) beta2 G X_i + lam f(t_i,Theta_i,P_{Theta_i}) + gamma_i] tau_N
            + Z_i Delta W_i + Delta M_i,
  X_0 = xi_0, Y_N = (1-lam) G X_N + lam g(X_N, P_{X_N}) + eta.
  G, beta1, beta2 here are those of (H.2(1)) for the generator (b,sigma,f,g). For the barred
  solution the same G, beta1, beta2 are used (the lemma names only one set of constants), with
  the barred coefficients in the lam-part.

## Hypotheses of Lemma A.2
1. (b,sigma,f,g) satisfies all of (H.2); (bar b, bar sigma, bar f, bar g) satisfies only
   (H.2(3)). Ambiguity A: whether "satisfies (H.2(3))" includes the preamble of (H.2) (domains
   and measurability). I read: yes for domains/typing and measurability (they must be a
   generator of the same shape); no Lipschitz and no monotonicity for the barred generator.
2. alpha, beta1, beta2, G from (H.2(1)) and L from (H.2(2)) of the unbarred generator.
3. N in N (N >= 1), lambda_0 in [0,1].
4. (phi,psi,gamma), (bar phi, bar psi, bar gamma) in M^2(0,T; R^n x R^{n x d} x R^m);
   eta, bar eta in L^2(F_T;R^m); xi_0, bar xi_0 in L^2(F_0;R^m). Ambiguity B: R^m for xi_0 is
   a typo (X_0 = xi_0 is R^n-valued); read literally with m != n the hypotheses are
   inconsistent, so the only sensible reading is L^2(F_0;R^n). A formal R^n is a
   representation choice I accept.
5. (X,Y,Z,M) in S_N solves the lambda-system on pi_N with lambda = lambda_0, generator
   (b,sigma,f,g), data (phi,psi,gamma,eta,xi_0); (bar X,...,bar M) in S_N solves it with the
   same lambda_0, barred generator and barred data.
6. delta X = X - bar X etc., delta phi = phi - bar phi, ..., delta xi_0 = xi_0 - bar xi_0.

## Conclusion
For all eps1, eps2, eps3 > 0:

LHS := min{1,alpha} E|G dX_N|^2 + sum_{i=0}^{N-1} E[ beta2 |G dX_i|^2
        + beta1 (|G^* dY_i|^2 + |G^* dZ_i|^2) ] tau_N

RHS := eps1 E|G^* dY_0|^2 + (1/(4 eps1)) E|d xi_0|^2 + eps2 E|G dX_N|^2
     + (1/(4 eps2)) E| lam0 (g(bar X_N, P_{bar X_N}) - bar g(bar X_N, P_{bar X_N})) + d eta |^2
     + sum_{i=0}^{N-1} E[ eps2 |G dX_i|^2 + eps3 (|G^* dY_i|^2 + |G^* dZ_i|^2)
          + (1/(4 eps2) + tau_N) | lam0 (hat f(t_i) - bar f(t_i)) + d gamma_i |^2
          + (1/(4 eps3) + tau_N ||G||^2) | lam0 (hat b(t_i) - bar b(t_i)) + d phi_i |^2
          + (1/(4 eps3)) | lam0 (hat sigma(t_i) - bar sigma(t_i)) + d psi_i |^2 ] tau_N
     + C sum_{i=0}^{N-1} E[ |dX_i|^2 + |dY_i|^2 + |dZ_i|^2 ] tau_N^2

and LHS <= RHS, where hat h(t_i) = h(t_i, bar X_i, bar Y_i, bar Z_i, P_{(bar X_i,bar Y_i,bar Z_i)})
(UNbarred coefficient at the barred solution) and bar h(t_i) = bar h(t_i, same arguments),
for h = b, sigma, f; the terminal term uses g and bar g at (bar X_N, P_{bar X_N}).
- The sigma term (1/(4 eps3)) |lam0(hat sigma - bar sigma) + d psi_i|^2 IS printed: in the source
  only the line break between the b term and the sigma term is commented out, the sigma term
  itself is on uncommented lines. (MachineChecked's passage text joins lines and keeps the
  `%`, so its text, read as LaTeX, would comment out the sigma term and the C term; that is a
  tool artifact, not the paper.)
- ||G|| is the spectral norm (stated in the proof, line 4707). A Frobenius norm would weaken
  the claim (larger RHS).
- |G^* dZ_i| is the Frobenius norm of an n x d matrix; |G dX| is Euclidean in R^m.
- Every E[...] is of a nonnegative quantity; the paper's expectations may be +infinity (the
  barred generator has no Lipschitz condition, so e.g. E|bar f(t_i, bar Theta_i, ...)|^2 need
  not be finite a priori). Then the inequality holds trivially in [0, infinity]. A Lean
  statement using a Bochner integral (0 on non-integrable functions) would be STRONGER than the
  paper there, unless integrability is assumed or lintegral is used.

## The constant C and quantifier order
"C_{(G,beta1,beta2,L)} is a constant depending only on G, beta1, beta2, L". My reading of the
printed claim: there is a function (G,beta1,beta2,L) -> C, i.e.
  for all G, beta1, beta2, L there is C such that for all (Omega, F, P, filtration, W, T, n, m,
  d consistent with G), all generators satisfying (H.2) with these constants, all barred
  generators, N, lambda_0, data, solutions and eps1, eps2, eps3 > 0: LHS <= RHS.
C may NOT depend on N, tau_N, T, lambda_0, eps_k, alpha, the data, the solutions, W, the
probability space, or d (G fixes n and m but not d; read literally C may not depend on d).
C real; requiring C >= 0 is harmless (the term it multiplies is >= 0, so a working C can be
replaced by max(C,0)).

Weaker readings and their content:
- C chosen after the generator (hence after G, beta1, beta2, L, alpha, T, the space and W) but
  before N, lambda_0, data, solutions and eps: a weaker but non-trivial form.
- C chosen after the solutions (or after eps): nearly vacuous. If
  S := sum E[|dX_i|^2+|dY_i|^2+|dZ_i|^2] tau^2 > 0 and LHS < infinity, a large C works
  trivially; only the degenerate case S = 0 (all differences zero before N) has content. Any
  clause of that shape does not express the printed claim.

## Other points
- M and bar M enter only through membership in S_N and the equations.
- The adaptedness of the generators in omega is not printed; a clause adding it is narrower
  than the printed lemma (honest verdict against this passage).
- No hypothesis relates bar g to Lipschitz/monotone; P_{bar X_N} is the law of bar X_N,
  P_{bar Theta_i} the joint law of (bar X_i, bar Y_i, bar Z_i) on R^{n+m+md}.

Comparison (verdict recorded 2026-11-12T12:35:26Z):
# Comparison: spec:MVFBSDE.PaperSpec.lemma_stab_a_priori_exp_uniform (Lemma A.2, "dependence of the constants")

Quantifier shape: forall n m, G : R^{m x n}, beta1 beta2 L, EXISTS C > 0, forall space (Omega,
P, F), T > 0, d, gen, gen', xi0, xi0', alpha, [AssumptionH1 gen G alpha beta1 beta2 L,
CoeffIntegrability gen'], N >= 1, lam in [0,1], s, s', [Admissible], [xi0, xi0' in L^2(F_0)],
W [IsDrivingMartingale], u, v [InSN, SolvesLambda], eps1 eps2 eps3 > 0: StabAprioriEstimate.

Matches my reading of "C depending only on G, beta1, beta2, L": C comes after G, beta1, beta2, L
(and n, m, which G's type fixes) and before everything else, in particular before d, T, alpha,
the space, W, N, lam, the data, the solutions and eps. C > 0 is harmless (the C term is
nonnegative). No adaptedness hypothesis is added. The conclusion is the definition reviewed as
its own unit (faithful with representation choices).

Not vacuous: the hypotheses are satisfiable non-trivially (example below), and C is fixed before
the solutions, so the C term cannot absorb the inequality.

Differences, all in the direction of a stronger Lean statement:
- gen' has no measurability hypothesis (the paper's "satisfies (H.2(3))" may or may not include
  the preamble's measurability; my ambiguity A): Lean omits it.
- AssumptionH1's measurability is per (t, mu), weaker than the paper's joint measurability.
Each makes the Lean claim broader; the printed claim is recovered by instantiation (a generator
measurable in the paper's sense satisfies the Lean hypothesis).
- xi0, xi0' in L^2(F_0; R^n) instead of the printed R^m: typo correction (ambiguity B), the only
  consistent reading.

## Hypotheses (common to the four Lemma A.2 clauses)

Checked against my locked reading. For the measurability-sensitive definitions (MemL2At,
GridAdaptedL2, IsGridMartingale, IsDrivingMartingale, InSN, Sources.Admissible,
CoeffIntegrability, Generator.IsMeasurable, Generator.IsAdapted, StronglyOrthogonal) I also read
the declaration's own source text in MVFBSDE/ after locking, to see the sigma-algebra that
`show` does not print: MemL2At P m X = StronglyMeasurable[m] X and MemLp X 2 P;
GridAdaptedL2 uses m = F(t_i); IsGridMartingale.adapted is StronglyMeasurable[F(t_i)];
Generator.IsMeasurable is measurability for m0 (x) Borel in (omega, theta) for each fixed t and
mu in P2; Generator.IsAdapted is the same for F_t (x) Borel (F_T (x) Borel for g).

- Space: Omega : Type, P probability, filtration F indexed by R, T > 0, n m d : N. Matches the
  standing setting (dimensions may be 0: harmless).
- gen satisfies AssumptionH1 = IsMeasurable + MonotonicityH1 (constants conditions: rank G =
  min m n, alpha, beta >= 0, alpha + beta1 > 0, beta1 + beta2 > 0, the m<n / m>n cases; the
  inequality (2.2) between expectations for L^2 triples and the g inequality) + LipschitzH1
  (L >= 0, a.s. in omega, for all t in [0,T]) + IntegrabilityH1 (xi0 in L^2(F_0), coefficients at
  (0, delta_0) in L^2(F_t), g in L^2(F_T)). Matches (H.2) as I read it; the per-(t, mu)
  measurability is weaker than the paper's joint measurability (a weaker hypothesis: harmless
  for the direction of the lemma). Assumption (H.2) itself is another unit's review.
- gen' satisfies CoeffIntegrability only: item (3)'s coefficient part, with no measurability
  of the preamble (my ambiguity A). Lean drops a hypothesis I read as possibly implied: broader,
  harmless (adding it recovers my reading).
- N >= 1, lam in [0,1]: matches.
- s, s' Admissible: phi_i, psi_i, gamma_i in L^2(F_{t_i}) for i < N, eta in L^2(F_T): matches
  M^2 on the grid and eta in L^2(F_T).
- xi0, xi0' in L^2(F_0; R^n): the printed R^m for xi0, bar xi0 is a typo (my ambiguity B); R^n
  is the only consistent reading.
- W: IsDrivingMartingale = grid-adapted L^2, martingale for F(t_i), E[DW_i DW_i^* | F_{t_i}] =
  tau I_d a.s.: matches the standing setting on the grid.
- u, v in S_N (InSN: X, Y, Z, M grid-adapted L^2, M_0 = 0 a.s., M a grid martingale, M W^*
  a grid martingale) and SolvesLambda with the SAME G, beta1, beta2, lam, with (xi0, gen, s)
  and (xi0', gen', s') respectively: matches the lambda-system term by term (forward drift and
  diffusion with (1-lam) beta1 (-G^T Y_i), (1-lam) beta1 (-G^T Z_i), backward driver
  (1-lam) beta2 G X_i, Z_i DW_i + DM_i, X_0 = xi0, Y_N = (1-lam) G X_N + lam g + eta), a.s.
  for each i.
- eps1, eps2, eps3 > 0; conclusion StabAprioriEstimate, reviewed as its own unit: faithful.
- Non-vacuity of the hypotheses: they are satisfiable non-trivially, e.g. n = m, G = I,
  beta1 = beta2 = alpha = 1, gen the linear generator b = -G^T y, sigma = -G^T z, f = G x,
  g = G x (monotone, Lipschitz), lam = 0, and two solutions of the linear system with
  different sources; so no clause is vacuous through its hypotheses.

## Verdict
broader (coverage full): the quantifier order and the conclusion match; the Lean drops the
barred generator's measurability and weakens the unbarred one's, which only strengthens it.

Witness: —
Verdict: broader — Instantiation that recovers the printed claim: given the paper's data, a generator (b, sigma, f, g)
measurable on Omega x [0,T] x R^.. x P_2 jointly is measurable in (omega, theta) for each fixed
(t, mu) (sections of a jointly measurable map), so it satisfies Generator.IsMeasurable; the
barred generator satisfies CoeffIntegrability whatever its measurability. Instantiate n, m, G,
beta1, beta2, L with the paper's, take the C the Lean gives, and the space, W, generators, data
and solutions as in the paper (xi0, bar xi0 R^n-valued, the only consistent reading of the
printed R^m). The conclusion is then the printed inequality with that C, which depends only on
G, beta1, beta2, L.

Coverage (recorded with the verdict): every clause, in one Lean statement
Disagreements with the author's review (shown 2026-11-12T12:35:48Z): None in substance. The author leaves the barred generator without any measurability (READINGS
row 34: "the second generator need not be measurable"), which I counted as a broadening (my
ambiguity A); the xi0' in R^n reading matches READINGS row 27 (typo for R^n). I recorded
"broader" rather than "faithful" for the dropped and weakened measurability hypotheses.
