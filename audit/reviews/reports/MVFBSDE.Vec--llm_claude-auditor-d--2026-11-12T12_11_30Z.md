### RSZ:assum:fbsde_discrete_exp, RSZ:def:MV-fbsde, RSZ:eq:MV-fbsde_exp, RSZ:eq:MV-fbsde_exp_lambda, RSZ:eq:Theta_bar_exp, RSZ:eq:error_law_exp, RSZ:intro:notation-inner-product, RSZ:item:integrable_exp, RSZ:item:lipschitz_exp, RSZ:item:monotone_exp, RSZ:sec2:H1-measurable, RSZ:sec2:driving-martingale, RSZ:sec2:random-coefficients, RSZ:sec2:solution-notion, RSZ:sec2:space-SN, RSZ:sec2:strong-orthogonality, RSZ:sec3:approximation: MVFBSDE.Vec
Pins: manuscript RSZ 2007.07731v3; project 0e7b15c8643cb54f8926872c12acf0091a3aaf49; hash bb2b0466dd1e5475cb2ee1d2b13560a2 (pl-fp-v1:ed0b56dcf86d0f0fa2ee2b06d7f66fa9067d4ba226c705a35eb24970bfe89ff8); source source=RSZ:intro:notation-inner-product@368a4e44919464351943220c72c4a301ddd0fcce88d20acde9dc5a95ebc541bf
Reviewer: llm:claude-auditor-d (model, claude-auditor-d, self-declared); 2026-11-12T12:11:30Z; same model family as the author: unknown
Phase 1 specification (locked 2026-11-12T12:08:14Z):
# Reading (mine): R^n, the vector type (def:MVFBSDE.Vec)

Passages: the notation paragraph on inner products (l.782-795) and every claim that uses R^n,
R^m, R^d (Assumption 1, (2.1), (2.3), Definition 2.1, the estimator, the auxiliary processes).

- Object: the real Euclidean space R^n for a dimension n in N (the paper's N is {1,2,...};
  n = 0 is never used, and allowing it would be harmless for a type).
- Structure the paper uses: the usual inner product <x,y> = sum_k x_k y_k and the norm it
  induces, |x| = sqrt(<x,x>) (Euclidean, NOT the sup norm). The norm enters the Lipschitz
  condition (H.1(2)), the L^2 spaces, W_2 (|x - y|^2), and the estimator (E|.|^2).
- Also needed: Borel measurable structure (laws, measurability of coefficients), completeness
  (Bochner integrals / conditional expectations of R^n-valued variables), and a vector-space
  structure for the differences and sums in the scheme.
- What a Lean definition should give: a type whose norm is the Euclidean 2-norm and whose inner
  product is the dot product. A type with the sup norm (e.g. a bare function type) would be a
  different norm: equivalent up to constants, but it changes L in (H.1(2)), W_2, and every
  constant of the estimates, so it would not be a harmless representation.
- Open/edge: none besides n = 0.

Comparison (verdict recorded 2026-11-12T12:10:45Z):
# Comparison: def:MVFBSDE.Vec

Verdict: faithful.

Lean: `Vec k := EuclideanSpace ℝ (Fin k)`. My reading asked for R^k with the dot product
and the Euclidean 2-norm, not the sup norm. EuclideanSpace is PiLp 2: norm sqrt(sum x_i^2),
inner product sum x_i y_i, Borel measurable space, complete. Matches every use (Lipschitz
condition, L^2, W_2, estimator). k = 0 allowed as a type: harmless.

Witness: —
Verdict: faithful
Coverage (recorded with the verdict): every clause, in one Lean statement
Disagreements with the author's review (shown 2026-11-12T12:10:55Z): # Disagreements with the author's account: def:MVFBSDE.Vec

None. The tool records no author review for this unit; the author's list of deviations
(audit/READINGS.md) describes this definition as I found it.
