### RSZ:def:MV-fbsde, RSZ:eq:MV-fbsde_exp, RSZ:eq:MV-fbsde_exp_lambda, RSZ:eq:Theta_bar_exp, RSZ:eq:error_law_exp, RSZ:sec2:solution-notion: MVFBSDE.Mat.mulVec
Pins: manuscript RSZ 2007.07731v3; project 0e7b15c8643cb54f8926872c12acf0091a3aaf49; hash 5b202f3f04469906430aeaa669bec50b (pl-fp-v1:2a2b3cf1964046a9698c1afca59534cfc2faf50bcda1003bce423a9799f184af); source source=RSZ:eq:MV-fbsde_exp@bcdb09fcc0c139fbe4084f68eae9a89373faeb0f5fab2ab0d6f12fffce79c5de
Reviewer: llm:claude-auditor-d (model, claude-auditor-d, self-declared); 2026-11-12T12:11:31Z; same model family as the author: unknown
Phase 1 specification (locked 2026-11-12T12:08:15Z):
# Reading (mine): matrix times vector (def:MVFBSDE.Mat.mulVec)

Passages: (2.1), (2.3), Definition 2.1, the estimator (3.1), the auxiliary process (eq. at
l.2048): the products sigma(...) Delta W_i (R^{n x d} times R^d -> R^n), Z_i Delta W_i
(R^{m x d} times R^d -> R^m), G X_i (R^{m x n} times R^n -> R^m), G^* Y_i
(R^{n x m} times R^m -> R^n).
- Object: the ordinary product (A v)_k = sum_l A_{kl} v_l, for A in R^{p x q}, v in R^q.
- Must be the standard (not transposed) product; transposes are applied explicitly with ^*.
- Edge: none.

Comparison (verdict recorded 2026-11-12T12:10:46Z):
# Comparison: def:MVFBSDE.Mat.mulVec

Verdict: faithful.

Lean: `mulVec z w := toLp 2 ((toMatrix z).mulVec w)`, i.e. (z w)_i = sum_j z_{ij} w_j with
z in R^{k x l}, w in R^l, result in Vec k. The ordinary (untransposed) product, as used in
sigma Delta W, Z Delta W (and G X, G^* Y if written through it). Matches.

Witness: —
Verdict: faithful
Coverage (recorded with the verdict): every clause, in one Lean statement
Disagreements with the author's review (shown 2026-11-12T12:10:56Z): # Disagreements with the author's account: def:MVFBSDE.Mat.mulVec

None. The tool records no author review for this unit; the author's list of deviations
(audit/READINGS.md) describes this definition as I found it.
