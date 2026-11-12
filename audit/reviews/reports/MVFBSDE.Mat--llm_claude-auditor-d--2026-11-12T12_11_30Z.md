### RSZ:assum:fbsde_discrete_exp, RSZ:def:MV-fbsde, RSZ:eq:MV-fbsde_exp, RSZ:eq:MV-fbsde_exp_lambda, RSZ:eq:Theta_bar_exp, RSZ:eq:error_law_exp, RSZ:intro:notation-identity, RSZ:intro:notation-inner-product, RSZ:item:integrable_exp, RSZ:item:lipschitz_exp, RSZ:item:monotone_exp, RSZ:sec2:H1-measurable, RSZ:sec2:driving-martingale, RSZ:sec2:random-coefficients, RSZ:sec2:solution-notion, RSZ:sec2:space-SN, RSZ:sec2:strong-orthogonality, RSZ:sec3:approximation: MVFBSDE.Mat
Pins: manuscript RSZ 2007.07731v3; project 0e7b15c8643cb54f8926872c12acf0091a3aaf49; hash d638f5253c6fa739e4157fbd82969d91 (pl-fp-v1:fd69eea89a64a313ef56660d5588e5b77a9b50c4b36f6b17fb5fb7d4923f5534); source source=RSZ:intro:notation-inner-product@368a4e44919464351943220c72c4a301ddd0fcce88d20acde9dc5a95ebc541bf
Reviewer: llm:claude-auditor-d (model, claude-auditor-d, self-declared); 2026-11-12T12:11:30Z; same model family as the author: unknown
Phase 1 specification (locked 2026-11-12T12:08:14Z):
# Reading (mine): R^{m x d}, the matrix type (def:MVFBSDE.Mat)

Passages: l.782-795 (inner product), and every claim using R^{m x d}, R^{n x d}, R^{m x n},
R^{d x d} (Z, sigma, G, Delta W (Delta W)^*, I_d, M W^*).

- Object: real m x d matrices, m, d in N.
- Inner product fixed by the paper: <z1, z2> = tr(z1^* z2) = sum_{k,l} z1_{kl} z2_{kl}
  (Frobenius / Hilbert-Schmidt), and |z| = sqrt(tr(z^* z)) the Frobenius norm. NOT the operator
  norm, NOT the entrywise sup norm (Mathlib's default on `Matrix` is the sup norm unless a
  different instance is chosen).
- This norm enters: the monotonicity condition (<sigma_1 - sigma_2, G^* dZ>, |G^* dZ|^2), the
  Lipschitz condition for sigma, |theta| for the triple, E|Z|^2 in L^2 / M^2, W_2 on
  P_2(R^{n+m+md}) where R^{m x d} is identified with R^{md} (Frobenius = Euclidean on R^{md}).
- Also used: products with vectors (Z_i Delta W_i, G X, G^* Y), products of matrices
  (G^* Z), transpose, identity I_d, outer products, and the equation
  E_i[Delta W (Delta W)^*] = tau I_d, which is an equality of matrices (componentwise a.s.,
  l.742-746).
- Need: Borel structure, completeness (conditional expectation of matrix-valued variables).
- Edge: dimensions 0 not used.

Comparison (verdict recorded 2026-11-12T12:10:46Z):
# Comparison: def:MVFBSDE.Mat

Verdict: faithful with representation choices.

Lean: `Mat k l := EuclideanSpace ℝ (Fin k × Fin l)`, not Mathlib's `Matrix` type (which
carries the sup norm by default). The norm is sqrt(sum_{kl} z_{kl}^2), the Frobenius norm, and
the inner product sum_{kl} z1_{kl} z2_{kl} = tr(z1^* z2), as l.789 requires. Matrix operations
are taken through Mat.toMatrix / Mat.ofMatrix (reviewed as separate units). Under the
identification Fin k x Fin l = Fin (kl) this is also the Euclidean structure of R^{kl}, which
is what the paper's P_2(R^{n+m+md}) uses.

Witness: —
Verdict: faithful with representation choices — # Representation choices: def:MVFBSDE.Mat

- Representation: R^{k x l} is the Euclidean space indexed by entry pairs (i, j) rather than the
  `Matrix` type. Harmless: it is the same set of real arrays, and the norm and inner product
  are exactly the Frobenius ones the paper fixes (l.789); products, transpose and identity are
  defined on the entries through toMatrix/ofMatrix, which preserve every entry.

Coverage (recorded with the verdict): every clause, in one Lean statement
Disagreements with the author's review (shown 2026-11-12T12:10:55Z): # Disagreements with the author's account: def:MVFBSDE.Mat

None. The tool records no author review for this unit; the author's list of deviations
(audit/READINGS.md) describes this definition as I found it.
