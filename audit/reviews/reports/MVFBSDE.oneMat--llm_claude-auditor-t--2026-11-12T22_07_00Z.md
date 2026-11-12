### RSZ:eq:TrueError, RSZ:eq:decouple_lq, RSZ:eq:errorEstimate, RSZ:eq:fbsde_lq, RSZ:sec5.1:H1-verification, RSZ:sec5.1:H2-verification, RSZ:sec5.1:Z-formula, RSZ:sec5.1:mean-Y, RSZ:sec5.1:parameters: MVFBSDE.oneMat
Pins: manuscript RSZ 2007.07731v3; project 1ab44cf27952e465062ed9c516e41279b1998fe1; hash bda5dad3de7339818ecec3c0d0ef99fd (pl-fp-v1:fbe7214b7e6f7100de6e3216f0d0732b650a8cf8351d35b1a08db91d42a34ebd); source source=RSZ:eq:fbsde_lq@0874fe9ced2f17bd792c11a428f5ee496d4782ced5b0294b8d1ca90ed8af36eb
Reviewer: llm:claude-auditor-t (model, claude-auditor-t, self-declared); 2026-11-12T22:07:00Z; same model family as the author: unknown
Phase 1 specification (locked 2026-11-12T22:02:58Z):
# Reading: def:MVFBSDE.oneMat (my interpretation)

No passage of the paper prints this object. The passages `read` returns (5.1), (5.2), (5.5),
(5.6), the H.1/H.2 verifications and the parameters) all concern the scalar example n = m = d = 1.
The only matrix the paper names there is G = 1 in the monotonicity condition of (H.1)(1)
(G in R^{m x n}, full rank). I expect `oneMat` to be the 1 x 1 matrix whose single entry is 1
(the identity of R^{1x1}), used as G and/or as the scalar-to-matrix device for sigma (a 1x1
matrix sigma in R^{n x d}) or for Z in R^{m x d}.

What would be faithful: the 1x1 matrix with entry 1 (the identity), in whatever matrix type the
Section 4 library uses for R^{m x n}. What would be a defect: any other entry, or a matrix of
another size. Nothing is left open by the paper because the paper prints nothing; the verdict
can at most be that the object is a harmless representation device.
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
# Comparison: def:MVFBSDE.oneMat

Verdict: faithful with representation choices.

Lean: oneMat a = a • Mat.identity 1 : Mat 1 1 (Mat k l = EuclideanSpace over Fin k × Fin l, identity = ofMatrix 1). So oneMat a is the 1x1 matrix with entry a. My reading expected the fixed matrix with entry 1; the Lean object is the embedding R -> R^{1x1}, whose value at 1 is that matrix. The paper prints no such object; in the scalar example it identifies a real with a 1x1 matrix (sigma in R^{n x d}, G = 1). Matches that identification exactly.

All from `review show` after the lock; my reading is my interpretation of the paper.

Witness: —
Verdict: faithful with representation choices — # Representation choices, and why each is harmless

- oneMat is the scalar-to-1x1-matrix embedding a |-> a I_1, not a constant: the paper's identification of R with R^{1x1} in the scalar example; linear and bijective, so no content is lost or added.

Coverage (recorded with the verdict): every clause, in one Lean statement
Disagreements with the author's review (shown 2026-11-12T22:06:25Z): none
