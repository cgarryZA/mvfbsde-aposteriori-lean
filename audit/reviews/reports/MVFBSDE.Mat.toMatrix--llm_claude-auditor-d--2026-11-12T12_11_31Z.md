### RSZ:assum:fbsde_discrete_exp, RSZ:def:MV-fbsde, RSZ:eq:MV-fbsde_exp, RSZ:eq:MV-fbsde_exp_lambda, RSZ:eq:Theta_bar_exp, RSZ:eq:error_law_exp, RSZ:intro:notation-inner-product, RSZ:item:monotone_exp, RSZ:sec2:solution-notion: MVFBSDE.Mat.toMatrix
Pins: manuscript RSZ 2007.07731v3; project 0e7b15c8643cb54f8926872c12acf0091a3aaf49; hash fbde5f0de48ed9df8718dbc366ea002e (pl-fp-v1:3b46fa33fd48e84f4c35e7a6594ac67675a99ac33547637242205dc2927a185e); source source=RSZ:intro:notation-inner-product@368a4e44919464351943220c72c4a301ddd0fcce88d20acde9dc5a95ebc541bf
Reviewer: llm:claude-auditor-d (model, claude-auditor-d, self-declared); 2026-11-12T12:11:31Z; same model family as the author: unknown
Phase 1 specification (locked 2026-11-12T12:08:15Z):
# Reading (mine): conversion to a plain matrix (def:MVFBSDE.Mat.toMatrix)

No counterpart in the paper (see the reading of Mat.ofMatrix). Expected: the inverse of
`ofMatrix`, returning the entries (A_{kl}) of an element of R^{m x d}, so that matrix
operations (product, transpose, trace) can be taken on ordinary matrices. Faithful iff it is
entry-preserving, linear, inverse to ofMatrix, and tr(toMatrix(z1)^T toMatrix(z2)) equals the
inner product of the type. Used where the paper writes G^*, sigma Delta W, Z Delta W.

Comparison (verdict recorded 2026-11-12T12:10:46Z):
# Comparison: def:MVFBSDE.Mat.toMatrix

Verdict: faithful.

Lean: `toMatrix z := fun i j => z (i, j)`: the entries of z as a `Matrix`. Inverse of
ofMatrix, entry-preserving, linear. Matches my reading.

Witness: —
Verdict: faithful
Coverage (recorded with the verdict): every clause, in one Lean statement
Disagreements with the author's review (shown 2026-11-12T12:10:56Z): # Disagreements with the author's account: def:MVFBSDE.Mat.toMatrix

None. The tool records no author review for this unit; the author's list of deviations
(audit/READINGS.md) describes this definition as I found it.
