### RSZ:intro:footnote-nonuniform: MVFBSDE.errorSqOn
Pins: manuscript RSZ 2007.07731v3; project 594e7dcfeb16374b52c1e42d9fc5de93e519d5bf; hash 8a3f44a305707607c6f53905a9fe4e63 (pl-fp-v1:a2a34155965079d6d2a18395e6d35a566a32cfcb544de51306b3953856c10b6f); source —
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

Unit: the squared error on a partition (left side of Theorems 3.1/3.2). Paper (uniform):
max_{i in 0..N} (E|Xh_i - X_i|^2 + E|Yh_i - Y_i|^2) + sum_{i=0}^{N-1} E|Zh_i - Z_i|^2 tau_N
+ E|Mh_N - M_N|^2. Non-uniform: tau_N replaced by Delta_i inside the sum. The max of the sum of the
two expectations (not the sum of separate maxima) over i = 0..N inclusive; Z sum excludes i = N;
M only at N. Norms Euclidean / Frobenius.

Comparison (verdict recorded 2026-11-13T16:24:38Z):
Comparison (reviewer's own).
Value: sup over i : Fin (N+1) of (E|dX_i|^2 + E|dY_i|^2) + sum over i : Fin N of E|dZ_i|^2 * step_i + E|dM_N|^2. Exactly the left side of Theorems 3.1/3.2 with tau_N -> Delta_i: the max of the sum, i = 0..N; Z sum over i < N; M at N only. Norms: Euclidean, Frobenius for Z (Mat with Euclidean norm).

Witness: —
Verdict: faithful with representation choices — Representation choices and why each is harmless:
1. Values in [0, infinity] (lintegral of the squared extended norm) instead of real expectations: for L2 processes the values are the paper's finite numbers; for others the paper's quantity is undefined or infinite and infinity is the natural value. No totalisation to 0.
2. Supremum over a finite nonempty index set = maximum.

Coverage (recorded with the verdict): every clause, in one Lean statement
Disagreements with the author's review (shown 2026-11-13T16:25:05Z): none
