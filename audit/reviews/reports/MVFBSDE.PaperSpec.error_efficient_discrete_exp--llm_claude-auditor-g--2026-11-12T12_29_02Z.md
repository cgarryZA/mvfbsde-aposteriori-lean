### RSZ:thm:error_efficient_discrete_exp: MVFBSDE.PaperSpec.error_efficient_discrete_exp
Pins: manuscript RSZ 2007.07731v3; project e397a21acb1b446b3b6725451124ad6e59cd8d1f; hash ed839d34f480cba1a0f44e544a2c22b4 (pl-fp-v1:77c64987e5c356e0f3f8eed8b017e8d5434e91c29f4f798bc9521cc33bfff127); source source=RSZ:thm:error_efficient_discrete_exp@8894c3fb65dd1bbff96c2225796bffc6dcf7a11284fd5025f7ccf202c81bc16e
Reviewer: llm:claude-auditor-g (model, claude-auditor-g, self-declared); 2026-11-12T12:29:02Z; same model family as the author: unknown
Phase 1 specification (locked 2026-11-12T12:24:23Z):
# Reading of Theorem 3.1 (efficiency), as printed

This is my interpretation.

Standing setting (my reading, from Section 1 "Notation" and Section 2 of arXiv v3): T > 0; a
complete probability space with a filtration F = (F_t)_{t in [0,T]}; for N in the naturals
(positive), the uniform grid t_i = i*tau_N, tau_N = T/N, i in {0..N}; E_i = E[. | F_{t_i}].
W is an R^d-valued square-integrable F-adapted martingale with E_i[dW_i dW_i^*] = tau_N I_d.
xi_0 in L^2(F_0; R^n). The generator (b, sigma, f, g) consists of (possibly random) measurable
functions b, sigma, f : Omega x [0,T] x R^n x R^m x R^{m x d} x P_2(R^{n+m+md}) -> R^n,
R^{n x d}, R^m and g : Omega x R^n x P_2(R^n) -> R^m. S_N (Definition 2.1): 4-tuples
(X, Y, Z, M) of F-adapted square-integrable processes valued in R^n, R^m, R^{m x d}, R^m, on
pi_N (constant on [t_i, t_{i+1})), with M_0 = 0 and M a martingale strongly orthogonal to W
(M W^* a martingale). S_N^0: those with M = 0. A solution of (2.1) on pi_N is a tuple in S_N
satisfying the forward/backward difference equations and X_0 = xi_0, Y_N = g(X_N, law X_N).
P_{Theta} denotes the law. Norms: Euclidean / Frobenius. "(H.1)" = Assumption 1 with items
(1) monotonicity (full-rank G in R^{m x n}, alpha, beta_1, beta_2 >= 0 with the sign
conditions), (2) Lipschitz with constant L (b, sigma, f in (theta, mu) with W_2; g in (x, nu)),
(3) integrability (xi_0 in L^2(F_0), b(.,.,0,delta_0), sigma(.,.,0,delta_0), f(.,.,0,delta_0)
in M^2, g(.,0,delta_0) in L^2(F_T)).
Note (mine): (H.1) states measurability of the coefficients jointly, and adaptedness only of
the coefficients at (0, delta_0) (item (3)); it does not state that b(t, Theta, law) is
F_t-measurable for F_t-measurable Theta. The proof of Theorem 3.1 uses "the adaptedness of
coefficients".

Claim. Hypothesis: only (H.1)(2), Lipschitz continuity with constant L (no monotonicity, no
integrability; xi_0 in L^2(F_0) and W as in the standing setting of (2.1)). Then there is C > 0,
depending only on T and L, such that for every N in the naturals, every (Xh, Yh, Zh, Mh) in S_N,
and every solution (X^pi, Y^pi, Z^pi, M^pi) in S_N of (2.1) on pi_N ("a solution": existence is
not asserted; the inequality is for any solution):

  errorSq(hat, pi) >= E_pi(Xh, Yh, Zh, Mh) / C,

where E_pi is the estimator (3.1) and errorSq the quantity on the left (max over i in 0..N of
E|dX_i|^2 + E|dY_i|^2, plus sum_{i<N} E|dZ_i|^2 tau_N, plus E|dM_N|^2).

Quantifiers. "depending only on T and L": C = C(T, L), chosen before N, the tuples, and also
uniform in the generator, xi_0, W, the filtration and the dimensions n, m, d. The strong reading
is: for all T, L there is C such that for every setting (dimensions, probability space, W,
xi_0, generator Lipschitz with L) and every N, ... The weaker reading fixes the data first and
asserts C exists uniform in N and the tuples; the printed "depending only on T and L" supports
the strong reading. Either way C must not depend on N.

Ambiguities and observations.
- The proof uses "the adaptedness of coefficients" (to drop cross terms in sum sigma dW and get
  E|dsigma_j dW_j|^2 = E|dsigma_j|^2 tau_N); (H.1)(2) does not grant it. Read literally the
  claim is for measurable (possibly non-adapted) Lipschitz coefficients, and I suspect it is
  false then (non-adapted sigma can make the sum of sigma dW terms grow with N). A correction
  adding adaptedness is a separate clause.
- E_pi involves E|g(Xh_N, law)|^2 etc.; without (H.1)(3) terms like E|b(t, Th, law)|^2 may be
  infinite, but the residuals are differences only after inserting the solution; the printed
  claim is an inequality between extended reals in that case (I read the estimator as a value in
  [0, infinity]; if infinite while the error is finite the claim would fail). Under Lipschitz
  plus existence of a solution in S_N the residual of the solution is 0, so the estimator of Xh
  is finite. A Real-valued Lean estimator that totalises a non-integrable expectation to 0 would
  differ only in such cases.
- C > 0 so the division is defined.

Comparison (verdict recorded 2026-11-12T12:28:13Z):
Lean: for all T > 0 and L, there is C > 0 such that for all positive n, m, d, every probability
space, filtration, xi0 and generator with IsMeasurable and LipschitzH1 L, all N >= 1, every driving
martingale W on pi_N, every u_hat in S_N and every solution u in S_N:
estimator(u_hat)/C <= errorSq(u_hat, u).
Against my reading: the hypothesis is (H.1)(2) only, plus the measurability of (H.1)'s preamble
(which is what a generator is in the paper, not an extra assumption). No adaptedness of the
coefficients is assumed, as printed. C is chosen after T and L only, before the dimensions, the
space, the generator, N, W and the tuples: the strong reading of 'depending only on T and L'.
Inequality direction and estimator/errorSq match (3.1) and the left side. 'a solution': every
solution. No xi0 hypothesis: harmless, since a solution in S_N has X_0 = xi0 a.s.

I read the source text of MemL2At, IsGridMartingale, IsDrivingMartingale, Generator.IsMeasurable, Generator.IsAdapted and CoeffIntegrability in MVFBSDE/Setting.lean and MVFBSDE/Generator.lean (those declarations only), after locking: GridAdaptedL2/MemL2At use StronglyMeasurable[F_{t_i}], IsGridMartingale uses StronglyMeasurable[F_{t_i}] and conditional expectations given F_{t_i}, IsMeasurable is for the ambient sigma-algebra m0 (x Borel), IsAdapted is Measurable[(F_t).prod Borel] for b, sigma, f and (F_T).prod Borel for g, CoeffIntegrability is MemL2At at F_t (F_T for g). These are the paper's sigma-algebras.

Representation choices common to the statements here, each harmless: (a) Omega in Type 0 and P a probability measure; (b) W given only at the grid points, as a grid process for each N (the paper allows a possibly piecewise-constant W adapted to pi_N, so W may depend on N; only the grid values enter (2.1), (3.1) and S_N); (c) no completeness or right-continuity of the filtration (only grid sigma-algebras and, for (H.1)(3) and adaptedness, F_t enter; a statement for every filtration implies the one for complete right-continuous ones, and the converse instances needed hold after completion); (d) values in [0, infinity] (ENNReal, lintegral), so non-integrable expectations are infinity, not 0; C > 0 real cast by ofReal; division in ENNReal by a positive finite constant; (e) the max over grid indices as iSup over Fin; Z indexed by Fin N; (f) N >= 1 for the paper's N in the naturals (tau_N = T/N); (g) laws as Measure.map, Lipschitz with W_2 as toReal of an ENNReal infimum, finite on P_2; (h) a solution means InSN plus the scheme a.s., quantified universally ('a/the solution').

Verdict: faithful with representation choices.

Witness: —
Verdict: faithful with representation choices — Representation choices common to the statements here, each harmless: (a) Omega in Type 0 and P a probability measure; (b) W given only at the grid points, as a grid process for each N (the paper allows a possibly piecewise-constant W adapted to pi_N, so W may depend on N; only the grid values enter (2.1), (3.1) and S_N); (c) no completeness or right-continuity of the filtration (only grid sigma-algebras and, for (H.1)(3) and adaptedness, F_t enter; a statement for every filtration implies the one for complete right-continuous ones, and the converse instances needed hold after completion); (d) values in [0, infinity] (ENNReal, lintegral), so non-integrable expectations are infinity, not 0; C > 0 real cast by ofReal; division in ENNReal by a positive finite constant; (e) the max over grid indices as iSup over Fin; Z indexed by Fin N; (f) N >= 1 for the paper's N in the naturals (tau_N = T/N); (g) laws as Measure.map, Lipschitz with W_2 as toReal of an ENNReal infimum, finite on P_2; (h) a solution means InSN plus the scheme a.s., quantified universally ('a/the solution').

Also: the measurability of (H.1)'s preamble is included as a hypothesis; it is the paper's definition of a generator, not part of (H.1)(2) proper, so including it is harmless.

Coverage (recorded with the verdict): every clause, in one Lean statement
Disagreements with the author's review (shown 2026-11-12T12:28:22Z): none
