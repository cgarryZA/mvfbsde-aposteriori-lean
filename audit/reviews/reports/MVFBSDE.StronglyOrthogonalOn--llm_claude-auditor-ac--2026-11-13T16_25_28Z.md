### RSZ:intro:footnote-nonuniform: MVFBSDE.StronglyOrthogonalOn
Pins: manuscript RSZ 2007.07731v3; project 594e7dcfeb16374b52c1e42d9fc5de93e519d5bf; hash bbc8d764fd4dd185e0cfe62e34580abb (pl-fp-v1:04a8da912bbe2fdc2822f9f89c6d95133c7d2aba517b139b1ed4a96b1e6d0af9); source —
Reviewer: llm:claude-auditor-ac (model, claude-auditor-ac, self-declared); 2026-11-13T16:25:28Z; same model family as the author: unknown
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

Unit: strong orthogonality of M to W on a partition (footnote to Definition 2.1): the
matrix process (M_t W_t^*) is a martingale; on the grid, M_i W_i^* (R^{m x d}) is a grid martingale
with respect to F_{t_i}. Equivalent (when M, W are square-integrable grid martingales) to
E_i[Delta M_i (Delta W_i)^*] = 0 for all i < N. Implicitly needs M_i W_i^* integrable (true for
L2 M, W).

Comparison (verdict recorded 2026-11-13T16:24:39Z):
Comparison (reviewer's own).
The grid process M_i W_i^* (outer product, R^{m x d}) is a grid martingale for F_{t_i}: the literal footnote of Definition 2.1 on the grid.

Witness: —
Verdict: faithful
Coverage (recorded with the verdict): every clause, in one Lean statement
Disagreements with the author's review (shown 2026-11-13T16:25:07Z): none
