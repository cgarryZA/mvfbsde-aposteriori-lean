### RSZ:intro:footnote-nonuniform: MVFBSDE.InSNOn
Pins: manuscript RSZ 2007.07731v3; project 594e7dcfeb16374b52c1e42d9fc5de93e519d5bf; hash 9205c0f9586e1b180000000000000000 (pl-fp-v1:6a75a22cb09ed6e70c4baa1454df8d87977a44d16a592933b5dd049c8df97f13); source —
Reviewer: llm:claude-auditor-ac (model, claude-auditor-ac, self-declared); 2026-11-13T16:25:27Z; same model family as the author: unknown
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

Unit: the space S_N (Definition 2.1) on a non-uniform partition. Paper: 4-tuples (X,Y,Z,M) in
M^2(0,T; R^n x R^m x R^{m x d} x R^m) defined on the grid, constant on [t_i,t_{i+1}), i.e. grid
processes; each component F_{t_i}-adapted and square integrable at each grid time i in {0..N};
M_0 = 0; M a martingale (along the grid) strongly orthogonal to W, i.e. (M_t W_t^*) is a
martingale (footnote to Def. 2.1). On a partition: same with the given partition's grid and
filtration F_{t_i}. Z_N is part of the tuple but plays no role except being adapted/L2. The
dependence on the step sizes is only through the grid; S_N does not use tau_N except via W
(strong orthogonality is with respect to the given W on that partition). Open: whether
strong orthogonality is stated as a property of M W^* being a grid martingale (literal) or as
E_i[Delta M_i Delta W_i^*] = 0 (equivalent given both are grid martingales and square integrable).

Comparison (verdict recorded 2026-11-13T16:24:37Z):
Comparison (reviewer's own).
Fields: X, Y, M grid-adapted and L2 at i = 0..N; Z adapted and L2 at i = 0..N-1 (Z indexed by Fin N); M 0 = 0 a.e.; M a grid martingale; M strongly orthogonal to W (M_i W_i^* a grid martingale). This is S_N of Definition 2.1 on the partition.

Witness: —
Verdict: faithful with representation choices — Representation choices and why each is harmless:
1. Processes are functions of the grid index (Fin (N+1) -> Omega -> E) with sigma-algebras F_{t_i} of a real-indexed filtration, instead of processes on [0,T] constant on [t_i,t_{i+1}): only grid values enter every object of Sections 2-3, so nothing is lost or gained.
2. Z has no value at t_N: Z_N never enters the scheme, the estimator or the error, so dropping it is harmless.
3. M_0 = 0 is stated almost surely; the paper's equalities are P-a.s. by its Notation paragraph.

Coverage (recorded with the verdict): every clause, in one Lean statement
Disagreements with the author's review (shown 2026-11-13T16:25:01Z): none
