### RSZ:sec3:Theta-bar-in-SN: MVFBSDE.PaperSpec.auxiliary_inSN
Pins: manuscript RSZ 2007.07731v3; project e397a21acb1b446b3b6725451124ad6e59cd8d1f; hash ed839d34f480cba10d5026a0344ec393 (pl-fp-v1:85aa9cc1fadba42ce5216f92c9467abeec92bac913b4ac200aef80df0eb4c032); source source=RSZ:sec3:Theta-bar-in-SN@5af10100378acc78fe77995b7945558c7f25a1409cc01ff47ba93e73680b6948
Reviewer: llm:claude-auditor-g (model, claude-auditor-g, self-declared); 2026-11-12T12:29:01Z; same model family as the author: unknown
Phase 1 specification (locked 2026-11-12T12:24:23Z):
# Reading of the claim that the auxiliary processes (3.2) lie in S_N, as printed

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

Passage (Section 3, after the proof of Theorem 3.1): "Suppose (H.1) holds and hat in S_N is a
given approximation on pi_N. We introduce the processes (Xb, Yb, Zb, Mb) in S_N such that
Zb = Zh, Mb = Mh, Xb_0 = Xh_0, Yb_0 = Yh_0 and for all i < N, (3.2):
dXb_i = b(t_i, Th_i, law Th_i) tau_N + sigma(t_i, Th_i, law Th_i) dW_i,
dYb_i = -f(t_i, Th_i, law Th_i) tau_N + Zh_i dW_i + dMh_i."

Implicit claim: the processes so defined (uniquely, by the recursion from i = 0, extended
piecewise-constantly) belong to S_N: each Xb_i, Yb_i is F_{t_i}-measurable and square
integrable; Zb, Mb are those of hat (so the S_N conditions on Z and M, M_0 = 0, martingale,
strong orthogonality, hold trivially). Hypotheses: (H.1) and hat in S_N.
Membership of Xb_{i+1} requires b(t_i, Th_i, law) tau_N + sigma(t_i, Th_i, law) dW_i to be
F_{t_{i+1}}-measurable; (H.1) does not grant this (coefficients are only measurable on Omega x
..., adapted at (0, delta_0)), so as printed the claim relies on an unstated adaptedness; I
suspect it is false as printed (a coefficient depending on an F_T-measurable, non F_{t_1}-
measurable random variable). Square integrability holds under (H.1) (Lipschitz plus
integrability, and E_i|dW_i|^2 = d tau_N).
Edge: "constant on [t_i, t_{i+1})": the processes are given at grid points; any formalisation as
grid sequences is a representation.

Comparison (verdict recorded 2026-11-12T12:28:15Z):
Lean: under AssumptionH1, N >= 1, a driving martingale W and u_hat in S_N, the tuple
Tuple.auxiliary P T N gen W u_hat is in S_N. Tuple.auxiliary: Z = Z_hat, M = M_hat, X_0 = X_hat_0,
Y_0 = Y_hat_0, X_{i+1} = X_i + tau_N b(t_i, Theta_hat_i, law) + sigma(...) dW_i, Y_{i+1} = Y_i -
tau_N f(...) + Z_hat_i dW_i + dM_hat_i (Fin.induction): exactly (3.2). InSN (source of MemL2At and
IsGridMartingale read) is adapted to F_{t_i} and square integrable, M_0 = 0 a.s., M a grid
martingale strongly orthogonal to W: S_N. Hypotheses as printed ((H.1), u_hat in S_N), no
adaptedness. Verdict: faithful with representation choices.

I read the source text of MemL2At, IsGridMartingale, IsDrivingMartingale, Generator.IsMeasurable, Generator.IsAdapted and CoeffIntegrability in MVFBSDE/Setting.lean and MVFBSDE/Generator.lean (those declarations only), after locking: GridAdaptedL2/MemL2At use StronglyMeasurable[F_{t_i}], IsGridMartingale uses StronglyMeasurable[F_{t_i}] and conditional expectations given F_{t_i}, IsMeasurable is for the ambient sigma-algebra m0 (x Borel), IsAdapted is Measurable[(F_t).prod Borel] for b, sigma, f and (F_T).prod Borel for g, CoeffIntegrability is MemL2At at F_t (F_T for g). These are the paper's sigma-algebras.

Representation choices common to the statements here, each harmless: (a) Omega in Type 0 and P a probability measure; (b) W given only at the grid points, as a grid process for each N (the paper allows a possibly piecewise-constant W adapted to pi_N, so W may depend on N; only the grid values enter (2.1), (3.1) and S_N); (c) no completeness or right-continuity of the filtration (only grid sigma-algebras and, for (H.1)(3) and adaptedness, F_t enter; a statement for every filtration implies the one for complete right-continuous ones, and the converse instances needed hold after completion); (d) values in [0, infinity] (ENNReal, lintegral), so non-integrable expectations are infinity, not 0; C > 0 real cast by ofReal; division in ENNReal by a positive finite constant; (e) the max over grid indices as iSup over Fin; Z indexed by Fin N; (f) N >= 1 for the paper's N in the naturals (tau_N = T/N); (g) laws as Measure.map, Lipschitz with W_2 as toReal of an ENNReal infimum, finite on P_2; (h) a solution means InSN plus the scheme a.s., quantified universally ('a/the solution').

Verdict: faithful with representation choices.

Witness: —
Verdict: faithful with representation choices — Representation choices common to the statements here, each harmless: (a) Omega in Type 0 and P a probability measure; (b) W given only at the grid points, as a grid process for each N (the paper allows a possibly piecewise-constant W adapted to pi_N, so W may depend on N; only the grid values enter (2.1), (3.1) and S_N); (c) no completeness or right-continuity of the filtration (only grid sigma-algebras and, for (H.1)(3) and adaptedness, F_t enter; a statement for every filtration implies the one for complete right-continuous ones, and the converse instances needed hold after completion); (d) values in [0, infinity] (ENNReal, lintegral), so non-integrable expectations are infinity, not 0; C > 0 real cast by ofReal; division in ENNReal by a positive finite constant; (e) the max over grid indices as iSup over Fin; Z indexed by Fin N; (f) N >= 1 for the paper's N in the naturals (tau_N = T/N); (g) laws as Measure.map, Lipschitz with W_2 as toReal of an ENNReal infimum, finite on P_2; (h) a solution means InSN plus the scheme a.s., quantified universally ('a/the solution').

Also: processes on the grid as Fin-indexed families, defined by Fin.induction; the piecewise-constant extension is implicit.

Coverage (recorded with the verdict): every clause, in one Lean statement
Disagreements with the author's review (shown 2026-11-12T12:28:21Z): none
