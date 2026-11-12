### RSZ:eq:error_law_Theta_bar_bwd_imp: MVFBSDE.PaperSpec.error_law_Theta_bar_bwd_imp
Pins: manuscript RSZ 2007.07731v3; project e397a21acb1b446b3b6725451124ad6e59cd8d1f; hash ed839d34f480cba1ac6b47f53a4d1bdd (pl-fp-v1:9809b255d11c8bf5c4959664fea5fd579dee617a9b46d367c5fc21749d3d40a5); source source=RSZ:eq:error_law_Theta_bar_bwd_imp@bdaef1500484517a3ac46ec7790fa5ea2a243057e0c0fd29f2450b3a624032b3
Reviewer: llm:claude-auditor-g (model, claude-auditor-g, self-declared); 2026-11-12T12:29:02Z; same model family as the author: unknown
Phase 1 specification (locked 2026-11-12T12:24:24Z):
# Reading of identity (3.3): the estimator in terms of the auxiliary processes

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

Setting: (H.1), hat in S_N, and (Xb, Yb, Zb, Mb) the auxiliary processes of (3.2) (Xb_0 = Xh_0,
Yb_0 = Yh_0, recursion). Claim ("it is clear that ... can be equivalently written as"):

  E_pi(hat) = E|Xh_0 - xi_0|^2 + E|Yh_N - g(Xh_N, law Xh_N)|^2
      + max_{i<N} E|Xh_{i+1} - Xb_{i+1}|^2 + max_{i<N} [ |Yh_{i+1} - Yb_{i+1}|^2 ].

The last term is printed without the expectation: read literally it is a random variable and
the equation would equate a number with a random variable, which is meaningless (or, read
pathwise, false in general). The evident intended reading is with E (a typo). I note it as a
printing defect; a faithful formalisation either uses E (the corrected reading, which should be
said) or refutes the literal one.
Check (mine): Xb_{i+1} = Xh_0 + sum_{j<=i}(b_j tau + sigma_j dW_j), so Xh_{i+1} - Xb_{i+1} is
exactly the forward residual of (3.1); Yb_{i+1} = Yh_0 + sum_{j<=i}(-f_j tau + Zh_j dW_j) +
Mh_{i+1} - Mh_0 with Mh_0 = 0, so Yh_{i+1} - Yb_{i+1} is the backward residual. The identity is
algebraic and needs no hypothesis beyond the definitions (Mh_0 = 0 used). Index ranges i < N.

Comparison (verdict recorded 2026-11-12T12:28:15Z):
Lean: under AssumptionH1, N >= 1, W driving, u_hat in S_N: estimator(u_hat) = meanSq(X_hat_0 - xi0)
+ meanSq(Y_hat_N - g(X_hat_N, law)) + sup_{i<N} meanSq(X_hat_{i+1} - Xbar_{i+1}) +
sup_{i<N} meanSq(Y_hat_{i+1} - Ybar_{i+1}), with the bars from Tuple.auxiliary (= (3.2)).
Against my reading: the hypotheses are the printed setting; the identity matches term by term,
except that the last term carries an expectation (meanSq) which the printed display omits. The
literal display equates a number with a random variable and is ill-typed; the clause takes the
evident reading with E. This is a correction of a typo inside a clause labelled 'as printed', and
it should be stated as such (I list it as a representation choice only because the literal
reading has no meaning; a reader of the clause is not told). Index ranges i < N, use of
M_hat_0 = 0 a.s. (from S_N; the a.e. equality suffices under lintegral).

Representation choices common to the statements here, each harmless: (a) Omega in Type 0 and P a probability measure; (b) W given only at the grid points, as a grid process for each N (the paper allows a possibly piecewise-constant W adapted to pi_N, so W may depend on N; only the grid values enter (2.1), (3.1) and S_N); (c) no completeness or right-continuity of the filtration (only grid sigma-algebras and, for (H.1)(3) and adaptedness, F_t enter; a statement for every filtration implies the one for complete right-continuous ones, and the converse instances needed hold after completion); (d) values in [0, infinity] (ENNReal, lintegral), so non-integrable expectations are infinity, not 0; C > 0 real cast by ofReal; division in ENNReal by a positive finite constant; (e) the max over grid indices as iSup over Fin; Z indexed by Fin N; (f) N >= 1 for the paper's N in the naturals (tau_N = T/N); (g) laws as Measure.map, Lipschitz with W_2 as toReal of an ENNReal infimum, finite on P_2; (h) a solution means InSN plus the scheme a.s., quantified universally ('a/the solution').

Verdict: faithful with representation choices.

Witness: —
Verdict: faithful with representation choices — Representation choices common to the statements here, each harmless: (a) Omega in Type 0 and P a probability measure; (b) W given only at the grid points, as a grid process for each N (the paper allows a possibly piecewise-constant W adapted to pi_N, so W may depend on N; only the grid values enter (2.1), (3.1) and S_N); (c) no completeness or right-continuity of the filtration (only grid sigma-algebras and, for (H.1)(3) and adaptedness, F_t enter; a statement for every filtration implies the one for complete right-continuous ones, and the converse instances needed hold after completion); (d) values in [0, infinity] (ENNReal, lintegral), so non-integrable expectations are infinity, not 0; C > 0 real cast by ofReal; division in ENNReal by a positive finite constant; (e) the max over grid indices as iSup over Fin; Z indexed by Fin N; (f) N >= 1 for the paper's N in the naturals (tau_N = T/N); (g) laws as Measure.map, Lipschitz with W_2 as toReal of an ENNReal infimum, finite on P_2; (h) a solution means InSN plus the scheme a.s., quantified universally ('a/the solution').

Main choice: the missing expectation in the last term of the printed display is supplied (the literal display is ill-typed). It is harmless as mathematics, but the clause is labelled 'as printed' and should say it corrects a typo.

Coverage (recorded with the verdict): every clause, in one Lean statement
Disagreements with the author's review (shown 2026-11-12T12:28:23Z): audit/READINGS.md and the author's records do not mention that the printed display (3.3) has no
expectation in its last term ('max_i [|Y_hat_{i+1} - Ybar_{i+1}|^2]'), while the 'as printed'
clause uses meanSq there. The correction is the evident one, but it should be recorded as a
reading (typo corrected) rather than left silent in a clause labelled 'as printed'.
