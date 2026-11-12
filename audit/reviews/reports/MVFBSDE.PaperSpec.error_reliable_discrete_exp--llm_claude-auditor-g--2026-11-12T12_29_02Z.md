### RSZ:thm:error_reliable_discrete_exp: MVFBSDE.PaperSpec.error_reliable_discrete_exp
Pins: manuscript RSZ 2007.07731v3; project e397a21acb1b446b3b6725451124ad6e59cd8d1f; hash ed839d34f480cba1030a5e79423fe33b (pl-fp-v1:189ccc782991fa0f7285ade3f7de9d49c77a7e3dd29daf7c387558b692394dd5); source source=RSZ:thm:error_reliable_discrete_exp@2917998881ef22239c679ee84d67e7917a75737ae2e570457c47b8447197ac3e
Reviewer: llm:claude-auditor-g (model, claude-auditor-g, self-declared); 2026-11-12T12:29:02Z; same model family as the author: unknown
Phase 1 specification (locked 2026-11-12T12:24:24Z):
# Reading of Theorem 3.2 (reliability), as printed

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

Claim. Hypothesis: all of (H.1) (monotonicity with G, alpha, beta_1, beta_2; Lipschitz with L;
integrability). Then there is C > 0 such that for all sufficiently large N (there is N_0; for all
N >= N_0) and every (Xh, Yh, Zh, Mh) in S_N,

  errorSq(hat, sol) <= C * E_pi(Xh, Yh, Zh, Mh),

where sol = (X^pi, Y^pi, Z^pi, M^pi) in S_N is "the" solution of (2.1) on pi_N (existence and
uniqueness are Theorem 2.? / Corollary results for N >= N_0; the theorem presupposes them).
Reading "the solution" as "every solution in S_N" is equivalent once uniqueness holds and is the
natural formalisation; reading it as an added existence conclusion is not printed here.

Quantifiers. Data fixed first (dimensions, space, W, xi_0, generator satisfying (H.1)); then
there exist C and N_0 (order: exists C, exists N_0 or exists N_0, exists C, equivalent as both
come before N); C does not depend on N or on the hat tuple. The theorem itself does not say what
C or N_0 depend on beyond that; Remark 3.1 adds the dependence of C (separate claim). N_0 is not
said to be uniform.

Observations. The proof uses Proposition 2.? (stability) and the auxiliary processes, which need
the coefficients adapted to lie in S_N. (H.1) as printed does not grant adaptedness of
b(t, Theta, law) for general adapted Theta. Read literally, the claim is under (H.1) only. The
estimator is finite under (H.1) for hat in S_N: |b(t, Th, law)| is bounded by the
F_t-measurable square-integrable |b(t,0,delta_0)| + L(|Th| + W_2(law, delta_0)), and likewise for
sigma, so E|sigma_j dW_j|^2 <= E[bound_j^2 E_j|dW_j|^2] = d tau_N E[bound_j^2] is finite even
without adaptedness of sigma_j itself.

Comparison (verdict recorded 2026-11-12T12:28:14Z):
Lean: for all positive n, m, d, T > 0, every probability space, filtration, xi0, generator, G,
alpha, beta1, beta2, L with AssumptionH1 (measurability, monotonicity, Lipschitz, integrability):
there exist C > 0 and N0 such that for all N >= max(1, N0), every driving martingale W on pi_N,
every u_hat in S_N and every solution u: errorSq(u_hat, u) <= C * estimator(u_hat).
Against my reading: hypothesis (H.1) as printed, without adaptedness; C and N0 after the data,
before N and the tuples; 'the solution' as every solution (equivalent given uniqueness, and
weaker than asserting existence). C and N0 are also before W: the paper lets the martingale W be
chosen for the grid (piecewise constant, with the covariance condition for pi_N), so W may depend
on N and a C uniform in N must be uniform in these W; I take this as the paper's own reading.

I read the source text of MemL2At, IsGridMartingale, IsDrivingMartingale, Generator.IsMeasurable, Generator.IsAdapted and CoeffIntegrability in MVFBSDE/Setting.lean and MVFBSDE/Generator.lean (those declarations only), after locking: GridAdaptedL2/MemL2At use StronglyMeasurable[F_{t_i}], IsGridMartingale uses StronglyMeasurable[F_{t_i}] and conditional expectations given F_{t_i}, IsMeasurable is for the ambient sigma-algebra m0 (x Borel), IsAdapted is Measurable[(F_t).prod Borel] for b, sigma, f and (F_T).prod Borel for g, CoeffIntegrability is MemL2At at F_t (F_T for g). These are the paper's sigma-algebras.

Representation choices common to the statements here, each harmless: (a) Omega in Type 0 and P a probability measure; (b) W given only at the grid points, as a grid process for each N (the paper allows a possibly piecewise-constant W adapted to pi_N, so W may depend on N; only the grid values enter (2.1), (3.1) and S_N); (c) no completeness or right-continuity of the filtration (only grid sigma-algebras and, for (H.1)(3) and adaptedness, F_t enter; a statement for every filtration implies the one for complete right-continuous ones, and the converse instances needed hold after completion); (d) values in [0, infinity] (ENNReal, lintegral), so non-integrable expectations are infinity, not 0; C > 0 real cast by ofReal; division in ENNReal by a positive finite constant; (e) the max over grid indices as iSup over Fin; Z indexed by Fin N; (f) N >= 1 for the paper's N in the naturals (tau_N = T/N); (g) laws as Measure.map, Lipschitz with W_2 as toReal of an ENNReal infimum, finite on P_2; (h) a solution means InSN plus the scheme a.s., quantified universally ('a/the solution').

Verdict: faithful with representation choices.

Witness: —
Verdict: faithful with representation choices — Representation choices common to the statements here, each harmless: (a) Omega in Type 0 and P a probability measure; (b) W given only at the grid points, as a grid process for each N (the paper allows a possibly piecewise-constant W adapted to pi_N, so W may depend on N; only the grid values enter (2.1), (3.1) and S_N); (c) no completeness or right-continuity of the filtration (only grid sigma-algebras and, for (H.1)(3) and adaptedness, F_t enter; a statement for every filtration implies the one for complete right-continuous ones, and the converse instances needed hold after completion); (d) values in [0, infinity] (ENNReal, lintegral), so non-integrable expectations are infinity, not 0; C > 0 real cast by ofReal; division in ENNReal by a positive finite constant; (e) the max over grid indices as iSup over Fin; Z indexed by Fin N; (f) N >= 1 for the paper's N in the naturals (tau_N = T/N); (g) laws as Measure.map, Lipschitz with W_2 as toReal of an ENNReal infimum, finite on P_2; (h) a solution means InSN plus the scheme a.s., quantified universally ('a/the solution').

Also: C and N0 uniform in W; the paper allows W to be chosen for each grid, so this is its reading.

Coverage (recorded with the verdict): every clause, in one Lean statement
Disagreements with the author's review (shown 2026-11-12T12:28:23Z): none
