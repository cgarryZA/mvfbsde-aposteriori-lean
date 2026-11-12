### RSZ:eq:TrueError, RSZ:eq:decouple_lq, RSZ:eq:errorEstimate, RSZ:eq:fbsde_lq, RSZ:sec5.1:H1-verification, RSZ:sec5.1:Z-formula, RSZ:sec5.1:mean-Y, RSZ:sec5.1:parameters: MVFBSDE.oneVec
Pins: manuscript RSZ 2007.07731v3; project 1ab44cf27952e465062ed9c516e41279b1998fe1; hash daef995ac11037ca9fc1d25b1dc27d2d (pl-fp-v1:642cbb4ebf66644a94ea2026d3ebd4d9b321b35e5bde22d555faa2ece517fd22); source source=RSZ:eq:fbsde_lq@0874fe9ced2f17bd792c11a428f5ee496d4782ced5b0294b8d1ca90ed8af36eb
Reviewer: llm:claude-auditor-t (model, claude-auditor-t, self-declared); 2026-11-12T22:07:01Z; same model family as the author: unknown
Phase 1 specification (locked 2026-11-12T22:02:58Z):
# Reading: def:MVFBSDE.oneVec (my interpretation)

No passage prints this object. In the scalar example n = m = d = 1, vectors of R^1 stand for the
scalars x, y and the increments; I expect `oneVec` to be the vector of R^1 (or of the library's
1-dimensional Euclidean type) with single coordinate 1, used to embed scalars (r |-> r * oneVec)
or to read a coordinate. Faithful: the 1-dimensional vector with coordinate 1. Defect: any other
value or dimension. The paper leaves nothing to compare beyond that; the question is only
whether it is a harmless representation device for R = R^1.
Setting (my reading of Section 5.1 of arXiv v3, lines 3265-3530). Equation numbers, checked
against the source (\numberwithin{equation}{section}; a subequations block is one number):
(5.1) = eq:fbsde_lq (5.1a fwd, 5.1b bwd), (5.2) = eq:decouple_lq, (5.3) = eq:X^P,
(5.4) = eq:X^P-1, (5.5) = eq:TrueError, (5.6) = eq:errorEstimate, (5.7) = eq:NKLambda.
The example is scalar: n = m = d = 1. Parameters x_0, T, c_alpha, sigma, c_x, hbar are stated
positive (line ~3283); c_g is NOT in that list (it appears only in Y_T = c_g X_T and later is set
to 0.3). Grid: uniform pi_N, tau_N = T/N, t_i = i tau_N, Delta W_i = W_{t_{i+1}} - W_{t_i}.
In the paper's general frame (Section 2, (2.1)/(H.1)) the generator is (b, sigma, f, g) with
b, sigma, f : Omega x [0,T] x R^n x R^m x R^{m x d} x P_2(R^{n+m+md}) -> ..., g : Omega x R^n x
P_2(R^n) -> R^m, and the backward equation is Delta Y = -f tau + Z Delta W + Delta M. This is my
interpretation, not the paper's words.

Comparison (verdict recorded 2026-11-12T22:06:07Z):
# Comparison: def:MVFBSDE.oneVec

Verdict: faithful with representation choices.

Lean: oneVec a = EuclideanSpace.single 0 a : Vec 1, the vector of R^1 with coordinate a. The paper identifies scalars with R^1 vectors when n = m = d = 1 (prints nothing for this). Exact match to that identification.

All from `review show` after the lock; my reading is my interpretation of the paper.

Witness: —
Verdict: faithful with representation choices — # Representation choices, and why each is harmless

- oneVec is the embedding R -> R^1, a |-> (a); bijective isometry, so the scalar example is represented without change.

Coverage (recorded with the verdict): every clause, in one Lean statement
Disagreements with the author's review (shown 2026-11-12T22:06:25Z): none
