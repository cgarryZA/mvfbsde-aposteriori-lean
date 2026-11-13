### RSZ:intro:footnote-nonuniform: MVFBSDE.IsGridMartingaleOn
Pins: manuscript RSZ 2007.07731v3; project 594e7dcfeb16374b52c1e42d9fc5de93e519d5bf; hash 8a07b1a5313b07f90000000000000000 (pl-fp-v1:67d828bb0b7f6760843f14f50c34bca3a39c2a90c0809d31d363847930c6b288); source —
Reviewer: llm:claude-auditor-ac (model, claude-auditor-ac, self-declared); 2026-11-13T16:25:27Z; same model family as the author: unknown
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

Unit: martingale along a partition's grid. Expected: a grid process U_0..U_N, each U_i
F_{t_i}-measurable and integrable, with E[U_{i+1} | F_{t_i}] = U_i a.s. for i < N (equivalently
for all i <= j <= N). This is the grid-restricted form of the paper's "martingale process" for
processes constant on [t_i,t_{i+1}). Used for M and for the strong orthogonality M W^*.

Comparison (verdict recorded 2026-11-13T16:24:38Z):
Comparison (reviewer's own).
Fields: each U_i strongly measurable, each U_i integrable, and E[U_{i+1} | F_{t_i}] = U_i a.e. for i < N. The one-step identity implies the multi-step one by the tower property. This is a martingale along the grid filtration.

Witness: —
Verdict: faithful with representation choices — Representation choices and why each is harmless:
1. Processes are functions of the grid index (Fin (N+1) -> Omega -> E) with sigma-algebras F_{t_i} of a real-indexed filtration, instead of processes on [0,T] constant on [t_i,t_{i+1}): only grid values enter every object of Sections 2-3, so nothing is lost or gained.
2. The tool's elaborated text of the 'adapted' field shows 'StronglyMeasurable (U i)' without a sigma-algebra, and no source is shown for this inductive, so I cannot see whether it is measurability for F_{t_i} or for the ambient sigma-algebra (the same display drops the [m] of MemL2At, whose source shows StronglyMeasurable[m]). Either way it is harmless where it is used in my units: for W and M adaptedness to F_{t_i} is separately required (GridAdaptedL2On), hence also for M_i W_i^*; and the condExp identity forces U_i, i < N, to be a.e. F_{t_i}-measurable anyway.

Coverage (recorded with the verdict): every clause, in one Lean statement
Disagreements with the author's review (shown 2026-11-13T16:25:04Z): None on substance. The author's account calls the 'adapted' field adapted to F_{t_i}; the review display shows `StronglyMeasurable (U i)` without a sigma-algebra and no source, so I could not confirm it. Harmless in every use in these units.
