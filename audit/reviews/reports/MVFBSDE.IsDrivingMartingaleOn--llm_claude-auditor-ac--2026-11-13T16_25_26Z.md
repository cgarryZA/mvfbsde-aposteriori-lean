### RSZ:intro:footnote-nonuniform: MVFBSDE.IsDrivingMartingaleOn
Pins: manuscript RSZ 2007.07731v3; project 594e7dcfeb16374b52c1e42d9fc5de93e519d5bf; hash 84c061873015820c0000000000000000 (pl-fp-v1:e3b3ae5ca0999125db1703981f8a3dc512293b00eb34f6a93246f7c20056e942); source —
Reviewer: llm:claude-auditor-ac (model, claude-auditor-ac, self-declared); 2026-11-13T16:25:26Z; same model family as the author: unknown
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

Unit: the driving noise on a partition. Paper (Sec. 2, after eq. (2.1), uniform): W is in
M^2(0,T;R^d) (F-adapted, square integrable), a martingale (possibly piecewise constant), with
E_i[Delta W_i (Delta W_i)^*] = tau_N I_d for all i < N, a.s. Non-uniform reading: W is
F-adapted, square integrable, a martingale along the grid (E_i[Delta W_i] = 0, i.e.
E[W_{i+1} | F_{t_i}] = W_i), and E_i[Delta W_i Delta W_i^*] = Delta_i I_d a.s. for all i < N.
Only the grid values W_{t_i} enter the scheme and estimator; a grid-indexed process adapted to
(F_{t_i}) is a representation of a piecewise-constant martingale (harmless). Not required: W_0 = 0,
Gaussianity, independence of increments. Conditional covariance is a matrix identity a.s.

Comparison (verdict recorded 2026-11-13T16:24:36Z):
Comparison (reviewer's own).
Fields: GridAdaptedL2On W (each W_i in L2(F_{t_i})), IsGridMartingaleOn W, and for each i < N the conditional expectation given F_{t_i} of the outer product Delta W_i Delta W_i^* equals step i * I_d a.e. This is the paper's condition with tau_N replaced by Delta_i, for the martingale W on the grid. Nothing extra (no W_0 = 0, no distributional assumption).

Witness: —
Verdict: faithful with representation choices — Representation choices and why each is harmless:
1. Processes are functions of the grid index (Fin (N+1) -> Omega -> E) with sigma-algebras F_{t_i} of a real-indexed filtration, instead of processes on [0,T] constant on [t_i,t_{i+1}): only grid values enter every object of Sections 2-3, so nothing is lost or gained.
2. The matrix Delta W Delta W^* is an element of the Euclidean space of m x d entries (Mat d d) and its conditional expectation is Mathlib's condExp in that space; equality a.e. is the paper's a.s. identity componentwise.

Coverage (recorded with the verdict): every clause, in one Lean statement
Disagreements with the author's review (shown 2026-11-13T16:25:00Z): none
