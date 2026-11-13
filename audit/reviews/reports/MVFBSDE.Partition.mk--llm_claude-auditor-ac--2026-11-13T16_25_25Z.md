### RSZ:intro:footnote-nonuniform: MVFBSDE.Partition.mk
Pins: manuscript RSZ 2007.07731v3; project 594e7dcfeb16374b52c1e42d9fc5de93e519d5bf; hash 8c190276c8602e460000000000000000 (pl-fp-v1:b2cd19163812a01ec3a1ef4fd26980a1c3c124c9ec31d71dfc94d0ccd367234d); source —
Reviewer: llm:claude-auditor-ac (model, claude-auditor-ac, self-declared); 2026-11-13T16:25:25Z; same model family as the author: unknown
Phase 1 specification (locked 2026-11-13T16:21:35Z):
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

Unit: the constructor of the partition structure; read with the structure. Expected: it
takes N and times t with t_0 = 0, t_N = T, strictly increasing (and any well-formedness proofs),
and builds the partition. Same reading as the partition: 0 = t_0 < ... < t_N = T.

Comparison (verdict recorded 2026-11-13T16:24:36Z):
Comparison (reviewer's own).
Constructor takes t, t 0 = 0, t (last N) = T, StrictMono t: the three properties of the partition 0 = t_0 < ... < t_N = T, nothing more.

Witness: —
Verdict: faithful
Coverage (recorded with the verdict): every clause, in one Lean statement
Disagreements with the author's review (shown 2026-11-13T16:24:58Z): none
