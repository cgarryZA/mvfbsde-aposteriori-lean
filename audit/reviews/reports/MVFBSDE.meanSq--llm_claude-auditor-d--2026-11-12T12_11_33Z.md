### RSZ:eq:error_law_exp: MVFBSDE.meanSq
Pins: manuscript RSZ 2007.07731v3; project 0e7b15c8643cb54f8926872c12acf0091a3aaf49; hash c1c67a487ececf47261f10f02f9972d5 (pl-fp-v1:6c03f35ce03f1775846ad17ebe6e97995b1af7bc8d5690b5a6bb7c6b46b1f1f6); source source=RSZ:eq:error_law_exp@11ede599e99e7e9c77fa52d9672b2d914a799b8d67989b14c77e44e5862cc593
Reviewer: llm:claude-auditor-d (model, claude-auditor-d, self-declared); 2026-11-12T12:11:33Z; same model family as the author: unknown
Phase 1 specification (locked 2026-11-12T12:08:16Z):
# Reading (mine): the mean square E[|U|^2] (def:MVFBSDE.meanSq)

Passage: the estimator (3.1), l.1535-1580: each term is E[|V|^2] for an R^n- or R^m-valued
random variable V (Xhat_0 - xi_0, Yhat_N - g(...), the partial-sum residuals).
- Object: E[|V|^2] = integral of |V(omega)|^2 dP(omega), |.| the Euclidean norm.
- Domain: in the paper every such V is in L^2 (the approximation is in S_N, coefficients
  satisfy (H.1)), so the value is finite. The paper does not define E|V|^2 for V outside L^2;
  if it did, it would be +infinity.
- Edge: a Lean Bochner integral returns 0 for a non-integrable |V|^2; this is harmless only
  where integrability is assumed or follows. A lintegral in [0, infinity] would match the
  "+infinity" convention. Norm must be the Euclidean one.

Comparison (verdict recorded 2026-11-12T12:10:47Z):
# Comparison: def:MVFBSDE.meanSq

Verdict: faithful with representation choices.

Lean: `meanSq P U := ∫⁻ ω, ‖U ω‖ₑ ^ 2 ∂P` in [0, ∞]. Matches E[|U|^2] with |.| the norm of E
(Euclidean for Vec/Mat/Triple); on L^2 it is the finite value, and outside L^2 it is +∞, not
the 0 a Bochner integral would give. So no totalisation problem.

Witness: —
Verdict: faithful with representation choices — # Representation choices: def:MVFBSDE.meanSq

- Value in [0, ∞] (lower Lebesgue integral of the extended norm squared) rather than a real
  number. Harmless: equal to the paper's E|U|^2 whenever it is finite, and +∞ otherwise, which is
  the conventional meaning; it never hides a non-integrable term as 0.

Coverage (recorded with the verdict): every clause, in one Lean statement
Disagreements with the author's review (shown 2026-11-12T12:10:57Z): # Disagreements with the author's account: def:MVFBSDE.meanSq

None. The tool records no author review for this unit; the author's list of deviations
(audit/READINGS.md) describes this definition as I found it.
