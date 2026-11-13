### RSZ:intro:footnote-nonuniform: MVFBSDE.estimatorOn
Pins: manuscript RSZ 2007.07731v3; project 594e7dcfeb16374b52c1e42d9fc5de93e519d5bf; hash a54feb1de5a2ab021945fd4e52037aef (pl-fp-v1:76e8342e7995fee86d1a52319c51166b1baeeb73e4fb91a58f829843d61af2cf); source —
Reviewer: llm:claude-auditor-ac (model, claude-auditor-ac, self-declared); 2026-11-13T16:25:29Z; same model family as the author: unknown
Phase 1 specification (locked 2026-11-13T16:21:36Z):
My interpretation (reviewer's own). The only passage is the footnote at line 776-778 of arXiv v3:
the paper works on a uniform grid for notational simplicity and asserts "similar results are valid
for nonuniform time-steps". The paper prints no non-uniform object; the intended reading is the
uniform object of Sections 2-3 with tau_N = T/N replaced by the i-th step Delta_i = t_{i+1} - t_i
of a partition 0 = t_0 < t_1 < ... < t_N = T. The introduction (lines 515-533) already writes the
estimator with Delta_j on a general grid pi = {0 = t_0 < ... < t_N = T}, and line 684 says the
discrete-only extra term is O(max_i Delta_i), which supports "largest step small" as the analogue
of "N >= N_0".
Standing setting (Sec. 1 Notation, Sec. 2): T > 0; complete probability space; filtration
F = (F_t)_{t in [0,T]}; E_i = E[. | F_{t_i}]; Delta U_i = U_{i+1} - U_i for i < N; U_i = U_{t_i}.
Dimensions n, m, d; X in R^n, Y in R^m, Z in R^{m x d}, M in R^m; W in R^d.

Unit: the estimator (3.1) on a partition. Paper (uniform, eq. error_law_exp):
E|Xh_0 - xi_0|^2 + E|Yh_N - g(Xh_N, Law Xh_N)|^2
+ max_{i<N} E| Xh_{i+1} - Xh_0 - sum_{j=0}^i ( b(t_j, Thh_j, Law Thh_j) tau_N + sigma(t_j, Thh_j,
Law Thh_j) Delta W_j ) |^2
+ max_{i<N} E| Yh_{i+1} - Yh_0 + sum_{j=0}^i ( f(t_j, Thh_j, Law Thh_j) tau_N - Zh_j Delta W_j )
- Mh_{i+1} |^2.
Non-uniform: tau_N -> Delta_j (as in the introduction's (1.2), which is the M = 0 case). Maxima
over i in 0..N-1; laws are of Xh_N and of the triple at t_j. Edge: N >= 1 so maxima are over
nonempty sets.

Comparison (verdict recorded 2026-11-13T16:24:39Z):
Comparison (reviewer's own).
Value: E|Xh_0 - xi_0|^2 + E|Yh_N - g(Xh_N, law Xh_N)|^2 + sup_{i<N} E|Xh_{i+1} - Xh_0 - sum_{j<=i}(Delta_j b(t_j, Thh_j, law Thh_j) + sigma(...) Delta W_j)|^2 + sup_{i<N} E|Yh_{i+1} - Yh_0 + sum_{j<=i}(Delta_j f(...) - Zh_j Delta W_j) - Mh_{i+1}|^2. Finset.Iic i over Fin N is j = 0..i. Signs, indices, laws (of the triple at t_j, of Xh_N) and the -Mh_{i+1} term match (3.1) with tau_N -> Delta_j, and the introduction's (1.2) when M = 0.

Witness: —
Verdict: faithful with representation choices — Representation choices and why each is harmless:
1. Values in [0, infinity] via lintegral; for L2 data the paper's finite values; no totalisation to 0.
2. Supremum over Fin N = maximum over i = 0..N-1 (N >= 1 is assumed by the statements; for N = 0 the sup is 0, a case the paper does not have).

Coverage (recorded with the verdict): every clause, in one Lean statement
Disagreements with the author's review (shown 2026-11-13T16:25:08Z): none
