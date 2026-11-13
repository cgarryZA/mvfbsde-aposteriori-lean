### RSZ:intro:footnote-nonuniform: MVFBSDE.Partition.t
Pins: manuscript RSZ 2007.07731v3; project 594e7dcfeb16374b52c1e42d9fc5de93e519d5bf; hash cfcf2938cc1934fa9438d7002ce9ffef (pl-fp-v1:c0c5338012c6a3be49b3319e5977936d4675d1e1ad7298ded4a2cc9442d3e0b2); source —
Reviewer: llm:claude-auditor-ac (model, claude-auditor-ac, self-declared); 2026-11-13T16:25:26Z; same model family as the author: unknown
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

Unit: the field projection giving the grid times t_i of a partition; read with the
structure. Expected: t_i for i in {0,...,N} with t_0 = 0, t_N = T, strictly increasing; uniform
case t_i = i tau_N. Values beyond N, if any, unconstrained and unused.

Comparison (verdict recorded 2026-11-13T16:24:36Z):
Comparison (reviewer's own).
Field projection t : Fin (N+1) -> R of the partition, the grid times t_0..t_N, with the structure's constraints.

Witness: —
Verdict: faithful
Coverage (recorded with the verdict): every clause, in one Lean statement
Disagreements with the author's review (shown 2026-11-13T16:24:59Z): none
