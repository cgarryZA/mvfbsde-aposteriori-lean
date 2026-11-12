### RSZ:sec3:estimator-equivalent-to-error: MVFBSDE.PaperSpec.estimator_equivalent_to_error
Pins: manuscript RSZ 2007.07731v3; project e397a21acb1b446b3b6725451124ad6e59cd8d1f; hash ed839d34f480cba1c8e4c6af2b21d141 (pl-fp-v1:d8b2f630f3acb957eb3400dcb24dfb482897f2a5e958d39c8ce3b0966afb3cda); source source=RSZ:sec3:estimator-equivalent-to-error@7e58011b50eb2dd4e5c249193a0cb74167c0dd58c4aefdec4e433a7593556fd9
Reviewer: llm:claude-auditor-g (model, claude-auditor-g, self-declared); 2026-11-12T12:29:03Z; same model family as the author: unknown
Phase 1 specification (locked 2026-11-12T12:24:24Z):
# Reading of the prose claim 'the estimator is equivalent to the squared L^2 error' (Section 3, before Theorem 3.1)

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

Claim: "as an efficient and reliable error estimator", E_pi(hat) is equivalent to errorSq(hat,
sol), sol the solution of (2.1). Read in context, it is the conjunction of Theorems 3.1 and 3.2
(the sentence anticipates them): under (H.1), there exist constants c, C > 0 (and N_0) such that
for all N >= N_0 and all hat in S_N,

  E_pi(hat)/c <= errorSq(hat, sol) <= C E_pi(hat).

Hypothesis: the paper does not repeat one in the sentence; the context (Section 3 opens with
(H.1) as standing "Throughout this work" from Section 2, and reliability needs (H.1)) gives
(H.1). "equivalent" is two-sided comparability with multiplicative constants independent of N
and of hat; uniform for sufficiently large N (reliability only for large N; efficiency for all
N). A Lean statement could use one constant for both directions (C with E/C <= err <= C E),
equivalent by taking max. Whether c, C may depend on the data: yes (the sentence says nothing).
Ambiguity: "equivalent" might also be read as for all N (not just large), which reliability
does not give; I read "sufficiently large N" as implied. The solution: any/the solution in S_N.

Comparison (verdict recorded 2026-11-12T12:28:14Z):
Lean: under AssumptionH1 there is C > 0 such that for ALL N >= 1, W, u_hat in S_N and solutions u:
estimator/C <= errorSq and errorSq <= C * estimator.
Against my reading: the sentence is the consequence of Theorems 3.1 and 3.2 ('Hence, as an
efficient and reliable error estimator'), and reliability is printed only for sufficiently large
N. The clause has no threshold N0: it asserts reliability for every N >= 1, which neither Theorem
3.2 nor the sentence's justification gives. The literal sentence names no N; so the clause is the
literal sentence read in its strongest form, not its weakest reasonable reading. It implies my
reading (take N0 = 1), so it is broader. If this clause is meant to be refuted, a counterexample at
small N would refute only this strong form, not what the paper claims. One constant for both
directions is harmless (take the max). No adaptedness, as printed.

I read the source text of MemL2At, IsGridMartingale, IsDrivingMartingale, Generator.IsMeasurable, Generator.IsAdapted and CoeffIntegrability in MVFBSDE/Setting.lean and MVFBSDE/Generator.lean (those declarations only), after locking: GridAdaptedL2/MemL2At use StronglyMeasurable[F_{t_i}], IsGridMartingale uses StronglyMeasurable[F_{t_i}] and conditional expectations given F_{t_i}, IsMeasurable is for the ambient sigma-algebra m0 (x Borel), IsAdapted is Measurable[(F_t).prod Borel] for b, sigma, f and (F_T).prod Borel for g, CoeffIntegrability is MemL2At at F_t (F_T for g). These are the paper's sigma-algebras.

Verdict: broader.

Witness: —
Verdict: broader — Instantiation recovering the printed claim (my reading, with 'sufficiently large N'): the Lean gives both inequalities for every N >= 1, so the printed claim follows with N0 = 1 (or any N0). The Lean claims more: reliability for every N >= 1, which Theorem 3.2 does not assert. Fix: add 'exists N0, for all N >= N0' after the constant, as in the adapted clause.

Coverage (recorded with the verdict): every clause, in one Lean statement
Disagreements with the author's review (shown 2026-11-12T12:28:24Z): I disagree with the author's scope note that the clause 'is their conjunction'. Theorem 3.2 gives
reliability only for sufficiently large N; the 'as printed' clause asserts both inequalities for
every N >= 1 with no threshold N0, so it is stronger than the conjunction of Theorems 3.1 and 3.2
(and the adapted clause has an N0, so the two clauses differ by more than adaptedness). Fix: put
'exists N0, for all N >= N0' in the 'as printed' clause, as in the adapted one.
