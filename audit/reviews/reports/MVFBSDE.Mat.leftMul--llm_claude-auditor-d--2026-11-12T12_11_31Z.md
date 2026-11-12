### RSZ:assum:fbsde_discrete_exp, RSZ:eq:MV-fbsde_exp_lambda, RSZ:item:monotone_exp: MVFBSDE.Mat.leftMul
Pins: manuscript RSZ 2007.07731v3; project 0e7b15c8643cb54f8926872c12acf0091a3aaf49; hash 4916fc6738b847215b23179c1513ed43 (pl-fp-v1:67716795422938beb26f550cff8f8e70f44ed180c112811e53c2f082fa6c22b5); source source=RSZ:item:monotone_exp@ea9becb100ecb88ddd77400505e29d525515c8e301b562a9df26a243f5b7a52d
Reviewer: llm:claude-auditor-d (model, claude-auditor-d, self-declared); 2026-11-12T12:11:31Z; same model family as the author: unknown
Phase 1 specification (locked 2026-11-12T12:08:15Z):
# Reading (mine): matrix times matrix (def:MVFBSDE.Mat.leftMul)

Passages: Assumption 1 (monotonicity: G^*(dZ), with G^* in R^{n x m}, dZ in R^{m x d}, product
in R^{n x d}, paired with sigma_1 - sigma_2 in R^{n x d} and squared |G^* dZ|^2 in Frobenius
norm), and (2.3) (the term (1 - lambda) beta_1 (-G^* Z_i) in R^{n x d}).
- Object: ordinary matrix product A B for A in R^{p x q}, B in R^{q x r}, (AB)_{kl} =
  sum_j A_{kj} B_{jl}. In the uses A = G^* (the transpose of G).
- Must multiply on the left (A B, not B A), with the result in the matrix type carrying the
  Frobenius norm.

Comparison (verdict recorded 2026-11-12T12:10:46Z):
# Comparison: def:MVFBSDE.Mat.leftMul

Verdict: faithful.

Lean: `leftMul A z := ofMatrix (A * toMatrix z)` for A a real p x k `Matrix`, z in Mat k l:
the product A z in R^{p x l} with the Frobenius structure. Left multiplication, as required.
The transpose in G^*(dZ) is supplied by the caller (A = G^T); whether claims do so is checked
in those units, not here.

Witness: —
Verdict: faithful
Coverage (recorded with the verdict): every clause, in one Lean statement
Disagreements with the author's review (shown 2026-11-12T12:10:56Z): # Disagreements with the author's account: def:MVFBSDE.Mat.leftMul

None. The tool records no author review for this unit; the author's list of deviations
(audit/READINGS.md) describes this definition as I found it.
