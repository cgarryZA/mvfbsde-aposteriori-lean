### RSZ:assum:fbsde_discrete_exp, RSZ:intro:notation-P2-W2, RSZ:item:lipschitz_exp: MVFBSDE.wasserstein2
Pins: manuscript RSZ 2007.07731v3; project 0e7b15c8643cb54f8926872c12acf0091a3aaf49; hash 6e694fea4529496c2b0846b717dd2a6a (pl-fp-v1:518bca92b16870b90ab86234c6fc75c5afd7758c298a980ea3b68ac52e7f50be); source source=RSZ:intro:notation-P2-W2@012eb4782f0114c4a3355560120cb1ad6166e834b6356bcdd30eec93d727f152
Reviewer: llm:claude-auditor-d (model, claude-auditor-d, self-declared); 2026-11-12T12:11:34Z; same model family as the author: unknown
Phase 1 specification (locked 2026-11-12T12:08:18Z):
# Reading (mine): the 2-Wasserstein distance (def:MVFBSDE.wasserstein2)

Passage l.812-820: W_2(mu1, mu2) = inf over nu in Pi(mu1, mu2) of
(int_{R^n x R^n} |x - y|^2 dnu(x,y))^{1/2}, for mu1, mu2 in P_2(R^n). Used in (H.1(2)) on
P_2(R^{n+m+md}) and P_2(R^n).
- |x - y| the Euclidean norm (on the triple space: the l^2 combination with Frobenius on z).
- The infimum is over a nonempty set (product coupling), and the cost is finite on P_2, so
  W_2 is a finite nonnegative real. inf of square roots = square root of inf (monotone), so
  placing the 1/2 power inside or outside is harmless.
- Edge: if a Lean version uses a real-valued integral, non-integrable costs give 0, but for
  mu_i in P_2 every coupling has finite cost (|x-y|^2 <= 2|x|^2 + 2|y|^2), so harmless on
  P_2; for measures outside P_2 the Lean value is irrelevant. If the Lean takes sInf in R over
  an empty or unbounded set it would be 0: must check nonemptiness is not an issue.
- The remark W_2^2 <= E|X1 - X2|^2 is a consequence, not part of the definition.

Comparison (verdict recorded 2026-11-12T12:10:49Z):
# Comparison: def:MVFBSDE.wasserstein2

Verdict: faithful with representation choices.

Lean: `wasserstein2 μ ν := ⨅ π ∈ couplings μ ν, (∫⁻ p, ‖p.1 - p.2‖ₑ^2 ∂π)^(1/2)` in [0,∞].
Matches inf over couplings of (int |x - y|^2 dnu)^{1/2} with the norm of E (Euclidean for Vec
and Triple). The infimum is in [0,∞], so no real-valued sInf / non-integrable-cost pitfall.

Witness: —
Verdict: faithful with representation choices — # Representation choices: def:MVFBSDE.wasserstein2

- Value in [0, ∞] (ENNReal infimum of lower integrals) instead of a real number on P_2. Harmless:
  for mu, nu in P_2 the product coupling exists and has finite cost (|x - y|^2 <= 2|x|^2 +
  2|y|^2), so the value is finite and equals the paper's W_2; ENNReal rpow 1/2 is monotone, so
  the placement of the square root is immaterial. Values for measures outside P_2 (possibly
  ∞, or ⊤ for an empty coupling set) are never used by the paper.
- Defined for any measures on any normed space E, not only P_2(R^n): broader domain,
  agreeing on the paper's domain.

Coverage (recorded with the verdict): every clause, in one Lean statement
Disagreements with the author's review (shown 2026-11-12T12:10:59Z): # Disagreements with the author's account: def:MVFBSDE.wasserstein2

None. The tool records no author review for this unit; the author's list of deviations
(audit/READINGS.md) describes this definition as I found it.
