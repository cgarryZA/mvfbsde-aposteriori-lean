### RSZ:intro:footnote-nonuniform: MVFBSDE.IsSolutionOn
Pins: manuscript RSZ 2007.07731v3; project 594e7dcfeb16374b52c1e42d9fc5de93e519d5bf; hash 1efd9d0cf8cf115b0478863ef9628ac4 (pl-fp-v1:429180d6314d232b250d7d41c5fd37fdc6cb5de492660bcbdbb9bbdc98a3957c); source —
Reviewer: llm:claude-auditor-ac (model, claude-auditor-ac, self-declared); 2026-11-13T16:25:29Z; same model family as the author: unknown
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

Unit: solution of the scheme on a partition (Definition 2.1): a 4-tuple in S_N (adapted, L2,
grid-constant, M_0 = 0, M martingale strongly orthogonal to W) that satisfies the system (2.1)
with tau_N -> Delta_i, initial value xi_0 and generator (b, sigma, f, g), driving martingale W.

Comparison (verdict recorded 2026-11-13T16:24:39Z):
Comparison (reviewer's own).
InSNOn (membership in S on the partition, with the given W) and SolvesSchemeOn (the scheme with Delta_i, xi_0, gen, W). Definition 2.1's 'solution in S_N' on the partition.

Witness: —
Verdict: faithful
Coverage (recorded with the verdict): every clause, in one Lean statement
Disagreements with the author's review (shown 2026-11-13T16:25:08Z): none
