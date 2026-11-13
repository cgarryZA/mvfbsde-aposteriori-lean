### RSZ:intro:footnote-nonuniform: MVFBSDE.IsDrivingMartingaleOn.mk
Pins: manuscript RSZ 2007.07731v3; project 594e7dcfeb16374b52c1e42d9fc5de93e519d5bf; hash fc31b3833cce68950000000000000000 (pl-fp-v1:87b8a18e8cb6144324cb1b6388ec8512c7a5776ac7824207928b88b9f22454b4); source —
Reviewer: llm:claude-auditor-ac (model, claude-auditor-ac, self-declared); 2026-11-13T16:25:26Z; same model family as the author: unknown
Phase 1 specification (locked 2026-11-13T16:21:34Z):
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

Unit: constructor of the driving-martingale predicate; read with it. Expected fields: adaptedness
of W_i to F_{t_i}, square integrability, the grid martingale property, and the conditional
covariance E_i[Delta W_i Delta W_i^*] = Delta_i I_d a.s. for i < N.

Comparison (verdict recorded 2026-11-13T16:24:37Z):
Comparison (reviewer's own).
Constructor with exactly the three fields: adapted and L2 on the grid, grid martingale, conditional covariance step i * I_d a.e. for i : Fin N. Same as the structure.

Witness: —
Verdict: faithful with representation choices — Representation choices and why each is harmless:
1. Processes are functions of the grid index (Fin (N+1) -> Omega -> E) with sigma-algebras F_{t_i} of a real-indexed filtration, instead of processes on [0,T] constant on [t_i,t_{i+1}): only grid values enter every object of Sections 2-3, so nothing is lost or gained.
2. The matrix Delta W Delta W^* is an element of the Euclidean space of m x d entries (Mat d d) and its conditional expectation is Mathlib's condExp in that space; equality a.e. is the paper's a.s. identity componentwise.

Coverage (recorded with the verdict): every clause, in one Lean statement
Disagreements with the author's review (shown 2026-11-13T16:25:00Z): none
