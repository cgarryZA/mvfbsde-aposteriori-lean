### RSZ:assum:fbsde_discrete_exp, RSZ:def:MV-fbsde, RSZ:eq:MV-fbsde_exp_lambda, RSZ:intro:notation-identity, RSZ:intro:notation-inner-product, RSZ:item:monotone_exp, RSZ:sec2:driving-martingale, RSZ:sec2:solution-notion, RSZ:sec2:space-SN, RSZ:sec2:strong-orthogonality, RSZ:sec3:approximation: MVFBSDE.Mat.ofMatrix
Pins: manuscript RSZ 2007.07731v3; project 0e7b15c8643cb54f8926872c12acf0091a3aaf49; hash 42187f205dd74af2b1d3fe0a8c526ca5 (pl-fp-v1:53a4f6107dbcad682d604306e0f8cbc0a126f6e470c57f682af7223b97d01f79); source source=RSZ:intro:notation-inner-product@368a4e44919464351943220c72c4a301ddd0fcce88d20acde9dc5a95ebc541bf
Reviewer: llm:claude-auditor-d (model, claude-auditor-d, self-declared); 2026-11-12T12:11:31Z; same model family as the author: unknown
Phase 1 specification (locked 2026-11-12T12:08:14Z):
# Reading (mine): conversion from a plain matrix (def:MVFBSDE.Mat.ofMatrix)

The paper has no such map; it treats R^{m x d} as the space of matrices with the Frobenius inner
product (l.782-795). If the formalisation represents R^{m x d} by a type carrying the
Frobenius/Euclidean structure (a wrapper), then `ofMatrix` should be the identification of an
ordinary real m x d matrix (entries A_{kl}) with the element of that type having the same
entries. Faithful iff: it is a bijection (inverse `toMatrix`), entry-preserving, linear, and
the inner product of the type pulled back through it is tr(A^* B). Used to write G (a matrix
in R^{m x n}), I_d, and products in the passages listed.

Comparison (verdict recorded 2026-11-12T12:10:46Z):
# Comparison: def:MVFBSDE.Mat.ofMatrix

Verdict: faithful.

Lean: `ofMatrix A := WithLp.toLp 2 (fun q => A q.1 q.2)`: the element of Mat k l with
entry A_{ij} at index (i, j). Entry-preserving, linear, inverse to toMatrix (toMatrix z i j =
z (i, j)). With the Euclidean structure of Mat (unit Mat), the induced inner product is
tr(A^* B). No paper counterpart is needed; it matches the criteria of my reading.

Witness: —
Verdict: faithful
Coverage (recorded with the verdict): every clause, in one Lean statement
Disagreements with the author's review (shown 2026-11-12T12:10:55Z): # Disagreements with the author's account: def:MVFBSDE.Mat.ofMatrix

None. The tool records no author review for this unit; the author's list of deviations
(audit/READINGS.md) describes this definition as I found it.
