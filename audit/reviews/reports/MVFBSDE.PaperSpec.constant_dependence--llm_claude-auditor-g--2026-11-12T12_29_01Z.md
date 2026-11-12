### RSZ:rmk:constant_dependence: MVFBSDE.PaperSpec.constant_dependence
Pins: manuscript RSZ 2007.07731v3; project e397a21acb1b446b3b6725451124ad6e59cd8d1f; hash ed839d34f480cba1bc22a6e8d20f6ea6 (pl-fp-v1:699470073ebc794ef7003fc64c09f080570fb1125e64d1085d756e7fc3906cbe); source source=RSZ:rmk:constant_dependence@d4bbd811636031dd7efd9f9d76212596e7402abbc1a577310ab5b1366e258da4
Reviewer: llm:claude-auditor-g (model, claude-auditor-g, self-declared); 2026-11-12T12:29:01Z; same model family as the author: unknown
Phase 1 specification (locked 2026-11-12T12:24:23Z):
# Reading of Remark 3.1 (dependence of the constant of Theorem 3.2), as printed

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

Claim (first and fourth sentences; the second is a pointer to proofs; the last sentence, about
Proposition 4.x, Theorem 4.x and Corollary 4.x/5.x, concerns other statements and I read it as
outside a Section 3 clause unless the clause says otherwise). The constant C of Theorem 3.2 can
be chosen as a function of: T, alpha, beta_1, beta_2, L of (H.1); ||G||_2; ||(G^*G)^{-1}G^*||_2
when m >= n; ||(GG^*)^{-1}G||_2 when n >= m (when m = n, both). In particular it does not depend
explicitly on the dimensions n, m, d.

Formal reading I would accept: there is a function C(T, alpha, beta_1, beta_2, L, s_1, s_2)
(s_1 = ||G||, s_2 = the relevant pseudo-inverse norm; when m = n either both, or the form makes
no difference) such that for every setting of any dimensions n, m, d, every probability space,
filtration, W, xi_0 and generator satisfying (H.1) with these constants, Theorem 3.2's inequality
holds with C(...) for all sufficiently large N and all hat in S_N. "depends on" is an upper-bound
claim: C is determined by those quantities (one may take it monotone, but this is not printed).
The threshold N_0 ("sufficiently large N") is not mentioned by the remark: the remark is silent
on whether N_0 is uniform. Under-claiming reading: N_0 may depend on the setting. A stronger
reading (N_0 also a function of the same constants) is plausible from the proof of Prop 2.? but
not printed.
Also "does not depend explicitly on m, n, d": the function must be the same across dimensions.
C must not depend on xi_0, W, or the particular generator beyond those constants.
Note "spectral norm" = operator 2-norm. (GG^*)^{-1}G is m x n; its norm equals that of the right
pseudo-inverse G^*(GG^*)^{-1} (transpose), so no ambiguity in value.

Comparison (verdict recorded 2026-11-12T12:28:14Z):
Lean: for all T > 0 and reals alpha, beta1, beta2, L, kappa, kappa1, kappa2 there is C > 0 such that
for all positive n, m, d and every G with specNorm G = kappa, (n <= m -> specNorm((G^T G)^{-1} G^T)
= kappa1), (m <= n -> specNorm((G G^T)^{-1} G) = kappa2), every setting with AssumptionH1 for these
G, alpha, beta1, beta2, L, there is N0 with the inequality of Theorem 3.2 with this C for all
N >= max(1, N0), W, u_hat, solutions u.
Against my reading: C is a function of exactly T, alpha, beta1, beta2, L, ||G||, and the
pseudo-inverse norms under the printed conditions m >= n and n >= m (both when m = n); it is
chosen before the dimensions (no explicit dependence on m, n, d), before xi0, W and the generator.
When only one condition applies the other kappa is unconstrained; since the claim for any fixed
value of it already ranges over all such G, this does not let C depend on anything else. N0 may
depend on the setting: the remark is silent on N0, and the clause does not over-claim. As printed,
no adaptedness. The remark's last sentence (Propositions/Theorems of Sections 4-5) is not covered:
coverage partial.

I read the source text of MemL2At, IsGridMartingale, IsDrivingMartingale, Generator.IsMeasurable, Generator.IsAdapted and CoeffIntegrability in MVFBSDE/Setting.lean and MVFBSDE/Generator.lean (those declarations only), after locking: GridAdaptedL2/MemL2At use StronglyMeasurable[F_{t_i}], IsGridMartingale uses StronglyMeasurable[F_{t_i}] and conditional expectations given F_{t_i}, IsMeasurable is for the ambient sigma-algebra m0 (x Borel), IsAdapted is Measurable[(F_t).prod Borel] for b, sigma, f and (F_T).prod Borel for g, CoeffIntegrability is MemL2At at F_t (F_T for g). These are the paper's sigma-algebras.

Representation choices common to the statements here, each harmless: (a) Omega in Type 0 and P a probability measure; (b) W given only at the grid points, as a grid process for each N (the paper allows a possibly piecewise-constant W adapted to pi_N, so W may depend on N; only the grid values enter (2.1), (3.1) and S_N); (c) no completeness or right-continuity of the filtration (only grid sigma-algebras and, for (H.1)(3) and adaptedness, F_t enter; a statement for every filtration implies the one for complete right-continuous ones, and the converse instances needed hold after completion); (d) values in [0, infinity] (ENNReal, lintegral), so non-integrable expectations are infinity, not 0; C > 0 real cast by ofReal; division in ENNReal by a positive finite constant; (e) the max over grid indices as iSup over Fin; Z indexed by Fin N; (f) N >= 1 for the paper's N in the naturals (tau_N = T/N); (g) laws as Measure.map, Lipschitz with W_2 as toReal of an ENNReal infimum, finite on P_2; (h) a solution means InSN plus the scheme a.s., quantified universally ('a/the solution').

Verdict: faithful with representation choices.

Witness: —
Verdict: faithful with representation choices — Representation choices common to the statements here, each harmless: (a) Omega in Type 0 and P a probability measure; (b) W given only at the grid points, as a grid process for each N (the paper allows a possibly piecewise-constant W adapted to pi_N, so W may depend on N; only the grid values enter (2.1), (3.1) and S_N); (c) no completeness or right-continuity of the filtration (only grid sigma-algebras and, for (H.1)(3) and adaptedness, F_t enter; a statement for every filtration implies the one for complete right-continuous ones, and the converse instances needed hold after completion); (d) values in [0, infinity] (ENNReal, lintegral), so non-integrable expectations are infinity, not 0; C > 0 real cast by ofReal; division in ENNReal by a positive finite constant; (e) the max over grid indices as iSup over Fin; Z indexed by Fin N; (f) N >= 1 for the paper's N in the naturals (tau_N = T/N); (g) laws as Measure.map, Lipschitz with W_2 as toReal of an ENNReal infimum, finite on P_2; (h) a solution means InSN plus the scheme a.s., quantified universally ('a/the solution').

Also: the dependence is encoded by universally quantified values kappa, kappa1, kappa2 of the norms, with C chosen after them; the unconstrained kappa in the one-sided cases is harmless (see comparison).

Coverage (recorded with the verdict): part of the claim, in one Lean statement
Disagreements with the author's review (shown 2026-11-12T12:28:22Z): Minor. The author's scope note doubts the remark as a meta-claim on proofs; I agree it is a
meta-claim, but the statement as formalised is a precise uniformity claim and I find it faithful.
The tool's findings call the matrix inverse's value at a singular matrix 'unresolved'; Mathlib's
Matrix inverse is defined (0 when the determinant is not a unit), and here G has full rank under
(H.1)(1), so the inverses used are genuine. The remark's last sentence is not covered by the
clause (coverage partial).
