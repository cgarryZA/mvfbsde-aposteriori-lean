### RSZ:intro:footnote-nonuniform: MVFBSDE.SolvesSchemeOn
Pins: manuscript RSZ 2007.07731v3; project 594e7dcfeb16374b52c1e42d9fc5de93e519d5bf; hash dfcd275743bd0ff70000000000000000 (pl-fp-v1:ac04f5dfe2d7227823d069b39ed721f93c49df9b182f83626380948b83d7852a); source —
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

Unit: the scheme (2.1) on a non-uniform partition. Paper: for all i < N,
X_{i+1} - X_i = b(t_i, Theta_i, Law(Theta_i)) tau_N + sigma(t_i, Theta_i, Law(Theta_i)) Delta W_i,
Y_{i+1} - Y_i = -f(t_i, Theta_i, Law(Theta_i)) tau_N + Z_i Delta W_i + Delta M_i,
X_0 = xi_0, Y_N = g(X_N, Law(X_N)); Theta_i = (X_i, Y_i, Z_i); Law(Theta_i) is the joint law of
the triple at t_i (in P_2 of R^{n+m+md}); equalities a.s. (componentwise, P-a.s., by the Notation
paragraph). Coefficients may be random (depend on omega). Non-uniform: tau_N replaced by Delta_i
in both drift terms; t_i the partition's times. sigma Delta W is matrix-vector; Z Delta W
likewise. Uses the grid time t_i (not the index) as the time argument.

Comparison (verdict recorded 2026-11-13T16:24:37Z):
Comparison (reviewer's own).
Fields: for each i < N, a.s. Delta X_i = step_i b(t_i, Theta_i, law Theta_i) + sigma(...) Delta W_i; for each i < N, a.s. Delta Y_i = -step_i f(t_i, Theta_i, law Theta_i) + Z_i Delta W_i + Delta M_i; X_0 = xi_0 a.e.; a.s. Y_N = g(X_N, law X_N). Theta_i = (X_i, Y_i, Z_i), law = pushforward of P, time argument t_i = pi.t i. Matches (2.1) with tau_N -> Delta_i; signs and terminal condition as printed.

Witness: —
Verdict: faithful with representation choices — Representation choices and why each is harmless:
1. Processes are functions of the grid index (Fin (N+1) -> Omega -> E) with sigma-algebras F_{t_i} of a real-indexed filtration, instead of processes on [0,T] constant on [t_i,t_{i+1}): only grid values enter every object of Sections 2-3, so nothing is lost or gained.
2. The a.s. quantifier is inside 'for each i'; with finitely many i this is equivalent to one null set for all i.
3. law P X = Measure.map X P; for the measurable processes of S_N this is the law; elsewhere (non-measurable) the value is not the paper's, but the predicate is only used together with InSNOn.

Coverage (recorded with the verdict): every clause, in one Lean statement
Disagreements with the author's review (shown 2026-11-13T16:25:02Z): none
