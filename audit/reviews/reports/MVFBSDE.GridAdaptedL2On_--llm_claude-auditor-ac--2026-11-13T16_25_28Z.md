### RSZ:intro:footnote-nonuniform: MVFBSDE.GridAdaptedL2On'
Pins: manuscript RSZ 2007.07731v3; project 594e7dcfeb16374b52c1e42d9fc5de93e519d5bf; hash 6307d4cc75015fddff7fc7380c634abd (pl-fp-v1:2b6847b4c9fc2a90deee826a74f4589be391019ddf29c366822e45f72ede0b39); source —
Reviewer: llm:claude-auditor-ac (model, claude-auditor-ac, self-declared); 2026-11-13T16:25:28Z; same model family as the author: unknown
Phase 1 specification (locked 2026-11-13T16:21:33Z):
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

Unit: a variant of grid adaptedness/square integrability (presumably for a different value
type or index convention). Expected: the same object as GridAdaptedL2On: each U_i, i in 0..N,
F_{t_i}-measurable and square integrable. If its range is 0..N-1 (e.g. for Z or for coefficient
processes along the grid), that matches the paper's use only where values at N are irrelevant.

Comparison (verdict recorded 2026-11-13T16:24:38Z):
Comparison (reviewer's own).
For all i : Fin N, U_i in L2(F_{t_i}) (index castSucc i = i). The grid M^2 membership for a process indexed by 0..N-1, used for Z, whose value at N plays no role.

Witness: —
Verdict: faithful
Coverage (recorded with the verdict): every clause, in one Lean statement
Disagreements with the author's review (shown 2026-11-13T16:25:07Z): none
