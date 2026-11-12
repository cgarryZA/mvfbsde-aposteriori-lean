### RSZ:assum:fbsde_discrete_exp, RSZ:def:MV-fbsde, RSZ:eq:MV-fbsde_exp, RSZ:eq:MV-fbsde_exp_lambda, RSZ:eq:Theta_bar_exp, RSZ:eq:error_law_exp, RSZ:intro:notation-inner-product, RSZ:item:monotone_exp, RSZ:sec2:solution-notion: MVFBSDE.Triple.mk
Pins: manuscript RSZ 2007.07731v3; project 0e7b15c8643cb54f8926872c12acf0091a3aaf49; hash 9c590acfd71bc04cda632d0af10bfb54 (pl-fp-v1:a43e93e351b5f29948acf797cd7cc66c50458d8cec69d4a3a9d6b4f9ce574561); source source=RSZ:intro:notation-inner-product@368a4e44919464351943220c72c4a301ddd0fcce88d20acde9dc5a95ebc541bf
Reviewer: llm:claude-auditor-d (model, claude-auditor-d, self-declared); 2026-11-12T12:11:32Z; same model family as the author: unknown
Phase 1 specification (locked 2026-11-12T12:08:16Z):
# Reading (mine): the triple constructor (def:MVFBSDE.Triple.mk)

Read with the triple type (see the reading of Triple). `Triple.mk x y z` should be the triple
(x, y, z) with x in R^n, y in R^m, z in R^{m x d}, in this order, as in Theta_i = (X_i, Y_i,
Z_i) (l.1160) and theta_i = (x_i, y_i, z_i) (l.987). Faithful iff it is the plain pairing with
no transformation of the components and the order x, y, z.

Comparison (verdict recorded 2026-11-12T12:10:47Z):
# Comparison: def:MVFBSDE.Triple.mk

Verdict: faithful.

Lean: `mk x y z := toLp 2 (Sum.elim x (Sum.elim y z))`: coordinates of x, then y, then the
entries of z, no transformation. Order x, y, z as theta = (x, y, z). Matches.

Witness: —
Verdict: faithful
Coverage (recorded with the verdict): every clause, in one Lean statement
Disagreements with the author's review (shown 2026-11-12T12:10:57Z): # Disagreements with the author's account: def:MVFBSDE.Triple.mk

None. The tool records no author review for this unit; the author's list of deviations
(audit/READINGS.md) describes this definition as I found it.
