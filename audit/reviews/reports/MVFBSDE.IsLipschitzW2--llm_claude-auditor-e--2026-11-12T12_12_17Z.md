### RSZ:assum:fbsde_discrete_exp, RSZ:item:lipschitz_exp: MVFBSDE.IsLipschitzW2
Pins: manuscript RSZ 2007.07731v3; project 0e7b15c8643cb54f8926872c12acf0091a3aaf49; hash f976564f1d2d75470a6c7784d2cdbbdc (pl-fp-v1:081137c0c1c3f91c53d77c3d9f95ae6a7825d53873e00b2004bceea3eb6452f1); source source=RSZ:item:lipschitz_exp@7dd4b7c74b8dca0df6fd45af8dff7049c0d222a1720a5b9268893bacaf08d404
Reviewer: llm:claude-auditor-e (model, claude-auditor-e, self-declared); 2026-11-12T12:12:17Z; same model family as the author: unknown
Phase 1 specification (locked 2026-11-12T12:08:10Z):
# Reading: the Lipschitz-in-(state, law) property used in (H.1)(2) (my interpretation)

Passage (H.1)(2), line 982-998. The unit is a helper predicate expressing, for a map
phi(theta, mu) (or (x, nu)) and a constant L, the inequality
  |phi(theta1, mu1) - phi(theta2, mu2)| <= L (|theta1 - theta2| + W_2(mu1, mu2))
for all theta1, theta2 in the Euclidean state space and all mu1, mu2 in P_2 of the state space.
Norms: |theta| Euclidean on R^n x R^m x R^{m x d} (Frobenius on the matrix part), consistent with
<theta1, theta2> = <x1,x2> + <y1,y2> + tr(z1^* z2); |.| on the codomain Euclidean/Frobenius.
W_2 is the 2-Wasserstein distance on P_2 for that Euclidean metric. Sum (not max) of the two
distances, a single L. Measures outside P_2 are not quantified over (the paper restricts to P_2;
for such measures W_2 could be infinite).
Note: since L is existential in (H.1)(2), a different equivalent norm would preserve the
existence of some L but change its value; L enters constants of later results, so the norm
matters for faithfulness of L, not for the truth of "there exists L".

Comparison (verdict recorded 2026-11-12T12:11:34Z):
# Comparison: IsLipschitzW2

Lean: IsLipschitzW2 L φ :≡ ∀ θ₁ θ₂, ∀ μ₁ μ₂ ∈ P2 E, ‖φ θ₁ μ₁ − φ θ₂ μ₂‖ ≤ L (‖θ₁−θ₂‖ +
(W₂(μ₁, μ₂)).toReal), with P2 E = probability measures with ∫‖x‖² < ∞ and W₂ the infimum over
couplings of (∫‖x−y‖² dπ)^{1/2} in [0,∞]. (The `show` text prints the exponent as `(1 / 2)`; the
JSON's source text has `(1 / 2 : ℝ)`, so it is the real square root, not a natural-number power.)
Matches: the sum |θ₁−θ₂| + W₂, one constant L, laws only in P_2, norm of the state space and of
the codomain the ambient norms (Euclidean / Frobenius for Triple, Vec, Mat), W₂ for the same norm.
Representation choice: W₂ valued in [0,∞] and converted with toReal (⊤ ↦ 0). For μ₁, μ₂ ∈ P_2
(with the Borel σ-algebra, as for the types used here) the product coupling gives a finite cost,
so W₂ < ∞ and toReal is the paper's value.
Verdict: faithful with representation choices.

Witness: —
Verdict: faithful with representation choices — 1. W₂ in [0,∞] with toReal: harmless, W₂(μ₁,μ₂) is finite for μ₁, μ₂ ∈ P_2 (product coupling,
   ∫‖x−y‖² ≤ 2∫‖x‖² + 2∫‖y‖²), and the predicate only quantifies over P_2.
2. Generic in the normed group E with its measurable-space instance: for the types the
   assumption instantiates (Triple n m d, Vec n) the instance is Borel and the norm Euclidean.

Coverage (recorded with the verdict): every clause, in one Lean statement
Disagreements with the author's review (shown 2026-11-12T12:11:45Z): none. READINGS.md row 9 gives the same treatment of toReal (finite on P_2).
