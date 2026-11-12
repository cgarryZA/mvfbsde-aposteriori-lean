### RSZ:assum:fbsde_discrete_exp, RSZ:def:MV-fbsde, RSZ:eq:MV-fbsde_exp, RSZ:eq:MV-fbsde_exp_lambda, RSZ:eq:Theta_bar_exp, RSZ:eq:error_law_exp, RSZ:intro:notation-inner-product, RSZ:item:integrable_exp, RSZ:item:lipschitz_exp, RSZ:item:monotone_exp, RSZ:sec2:H1-measurable, RSZ:sec2:random-coefficients, RSZ:sec2:solution-notion: MVFBSDE.Triple
Pins: manuscript RSZ 2007.07731v3; project 0e7b15c8643cb54f8926872c12acf0091a3aaf49; hash d68fe71f65d1320f254a67b52e6d8e73 (pl-fp-v1:58322f080e6a255f6c14b0f222e3cb5c3645656422f20087349ac4bdccb54c7e); source source=RSZ:intro:notation-inner-product@368a4e44919464351943220c72c4a301ddd0fcce88d20acde9dc5a95ebc541bf
Reviewer: llm:claude-auditor-d (model, claude-auditor-d, self-declared); 2026-11-12T12:11:32Z; same model family as the author: unknown
Phase 1 specification (locked 2026-11-12T12:08:15Z):
# Reading (mine): the triple space R^n x R^m x R^{m x d} (def:MVFBSDE.Triple)

Passages: l.782-795 and every claim with theta = (x,y,z) or Theta = (X,Y,Z), and laws
P_Theta in P_2(R^{n+m+md}).
- Object: triples theta = (x, y, z), x in R^n, y in R^m, z in R^{m x d}.
- Inner product fixed by the paper: <theta1, theta2> = <x1,x2> + <y1,y2> + <z1,z2> (with the
  Frobenius product on z), hence |theta|^2 = |x|^2 + |y|^2 + |z|^2: the l^2 combination of the
  three norms, NOT the max of them (Mathlib's default norm on a product type is the max).
- Where it matters: Lipschitz condition (H.1(2)), |theta1 - theta2|; W_2 on
  P_2(R^{n+m+md}) (cost |theta1 - theta2|^2), which the paper writes as a space of measures on
  R^{n+m+md}: the triple is identified with R^{n+m+md} with its Euclidean norm, consistent with
  the l^2 combination. A max norm would change L and W_2 (equivalent within a factor sqrt 3)
  and is not a harmless choice.
- Needed: vector space, Borel structure, completeness.

Comparison (verdict recorded 2026-11-12T12:10:47Z):
# Comparison: def:MVFBSDE.Triple

Verdict: faithful with representation choices.

Lean: `Triple n m d := EuclideanSpace ℝ (Fin n ⊕ Fin m ⊕ (Fin m × Fin d))`. Norm:
|theta|^2 = sum over all coordinates = |x|^2 + |y|^2 + |z|_F^2 and inner product the sum of the
three inner products (l.791), NOT the max norm of a product type. It is a Euclidean space of
dimension n + m + md, so P_2 and W_2 on it are those of R^{n+m+md} with the Euclidean metric,
as (H.1) requires.

Witness: —
Verdict: faithful with representation choices — # Representation choices: def:MVFBSDE.Triple

- Representation: the triple space is a single Euclidean space indexed by the disjoint union
  of the coordinate sets, rather than a product type. Harmless: the norm and inner product are
  exactly the paper's l^2 combination (l.791), and it is isometric to R^{n+m+md}, which is the
  space the paper puts the laws P_Theta in.

Coverage (recorded with the verdict): every clause, in one Lean statement
Disagreements with the author's review (shown 2026-11-12T12:10:57Z): # Disagreements with the author's account: def:MVFBSDE.Triple

None. The tool records no author review for this unit; the author's list of deviations
(audit/READINGS.md) describes this definition as I found it.
