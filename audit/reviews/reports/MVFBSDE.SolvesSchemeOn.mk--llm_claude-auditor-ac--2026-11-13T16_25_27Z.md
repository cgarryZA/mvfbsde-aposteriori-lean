### RSZ:intro:footnote-nonuniform: MVFBSDE.SolvesSchemeOn.mk
Pins: manuscript RSZ 2007.07731v3; project 594e7dcfeb16374b52c1e42d9fc5de93e519d5bf; hash 182c630275dbe60f0000000000000000 (pl-fp-v1:4bf368733b181207eb6f8cd55133925f9d4322c3d60deeaad2c5916650ab4c3e); source —
Reviewer: llm:claude-auditor-ac (model, claude-auditor-ac, self-declared); 2026-11-13T16:25:27Z; same model family as the author: unknown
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

Unit: constructor of the scheme predicate; read with it. Expected fields: X_0 = xi_0 a.s.;
the forward and backward recursions for each i < N with Delta_i as step, a.s.; terminal
condition Y_N = g(X_N, Law X_N) a.s.

Comparison (verdict recorded 2026-11-13T16:24:37Z):
Comparison (reviewer's own).
Constructor with exactly the four fields (forward recursion, backward recursion, initial and terminal conditions), as for the structure.

Witness: —
Verdict: faithful with representation choices — Representation choices and why each is harmless:
1. Processes are functions of the grid index (Fin (N+1) -> Omega -> E) with sigma-algebras F_{t_i} of a real-indexed filtration, instead of processes on [0,T] constant on [t_i,t_{i+1}): only grid values enter every object of Sections 2-3, so nothing is lost or gained.
2. The a.s. quantifier is inside 'for each i'; with finitely many i this is equivalent to one null set for all i.
3. law P X = Measure.map X P; for the measurable processes of S_N this is the law; elsewhere (non-measurable) the value is not the paper's, but the predicate is only used together with InSNOn.

Coverage (recorded with the verdict): every clause, in one Lean statement
Disagreements with the author's review (shown 2026-11-13T16:25:03Z): none
