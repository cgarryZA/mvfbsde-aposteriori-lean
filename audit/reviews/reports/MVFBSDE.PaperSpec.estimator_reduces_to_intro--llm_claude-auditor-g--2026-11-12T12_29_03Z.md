### RSZ:sec3:estimator-reduces-to-intro: MVFBSDE.PaperSpec.estimator_reduces_to_intro
Pins: manuscript RSZ 2007.07731v3; project e397a21acb1b446b3b6725451124ad6e59cd8d1f; hash ed839d34f480cba1971f2af91ac31cea (pl-fp-v1:a19c9b645d64fdd449fe9fa32be9937e0ec73117d1a5e054e215108d93eb3ccf); source source=RSZ:sec3:estimator-reduces-to-intro@da4256ff3ec4d93c03bde50dc81020e39a3870bdde14cf96bcf82077f892c03d
Reviewer: llm:claude-auditor-g (model, claude-auditor-g, self-declared); 2026-11-12T12:29:03Z; same model family as the author: unknown
Phase 1 specification (locked 2026-11-12T12:24:25Z):
# Reading of the claim that (3.1) reduces to (1.2) when Mh = 0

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

Claim: for a numerical solution (Xh, Yh, Zh) in S_N^0 (i.e. (Xh, Yh, Zh, 0) in S_N), the
estimator (3.1) evaluated at (Xh, Yh, Zh, 0) equals the introduction's estimator (1.2) of
(Xh, Yh, Zh), on the grid pi_N (so Delta_j = tau_N, t_N = T, Yh_T = Yh_N). Same xi_0, W,
generator. Hypotheses: none beyond the setting (the identity is algebraic: the -Mh_{i+1} term
vanishes). Also "takes a more general form" and "takes into account numerical approximations of
M" are descriptive, not formal claims. The membership in S_N^0 is a hypothesis of the printed
sentence; a statement for arbitrary triples would be broader (harmless).

Comparison (verdict recorded 2026-11-12T12:28:15Z):
Lean: for (X, Y, Z) with ofTriple X Y Z = (X, Y, Z, 0) in S_N^0, N >= 1, W driving:
estimator(X, Y, Z, 0) = introEstimator on the grid gridTime T N. On this grid t_{j+1} - t_j =
tau_N, t_N = T, the Theta are the same, and the -M_{i+1} term vanishes since M = 0: the printed
reduction. Hypotheses: S_N^0 as printed; W driving and the setting are standing. Verdict: faithful.

Verdict: faithful.

Witness: —
Verdict: faithful
Coverage (recorded with the verdict): every clause, in one Lean statement
Disagreements with the author's review (shown 2026-11-12T12:28:24Z): none
