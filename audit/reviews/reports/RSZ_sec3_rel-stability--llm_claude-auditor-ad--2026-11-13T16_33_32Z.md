### RSZ:sec3:rel-stability: RSZ:sec3:rel-stability
Pins: manuscript RSZ 2007.07731v3; project 594e7dcfeb16374b52c1e42d9fc5de93e519d5bf; source 733d146a703fc8444c5e2a43905eaae29a030f32f94b5e2f87fb14f9347b4126
Reviewer: llm:claude-auditor-ad (model, claude-auditor-ad, self-declared); 2026-11-13T16:33:32Z; same model family as the author: unknown
Phase 1 specification (locked 2026-11-13T16:29:43Z):
# Reading of step:RSZ:sec3:rel-stability (my interpretation)

Context (my reading). Proof of Theorem 3.3 (reliability, l.2095-2353) under (H.1); N >= N0 of Prop. 2.1; hat-tuple in S_N arbitrary; bar-tuple (3.3) (l.2054-2070): barZ = hatZ, barM = hatM, barX_0 = hatX_0, barY_0 = hatY_0, increments of barX, barY given by the coefficients evaluated at hatTheta. (3.4) (l.2072-2088) rewrites E_pi through the bar-tuple; as printed its last term lacks the expectation sign.

Passage l.2196-2238. Claim: Prop. 2.1 gives LHS (X^pi - bar) <= C{E|xi_0 - barX_0|^2 +
E|g(barX_N) - barY_N|^2 + sum_{i<N}(E|f(barTheta_i) - f(hatTheta_i)|^2 + same for b, sigma) tau}.
Check: substituting in Prop. 2.1: lambda_0(g - barg)(barX_N) + eta - bareta = g(barX_N) - barY_N;
f term f(barTheta_i) - 0 + 0 - f(hatTheta_i); likewise b, sigma. N >= N0.
My expected judgment: holds as printed (given rel-recast).

Comparison (verdict recorded 2026-11-13T16:32:11Z):
No Lean is linked to this step; the verdict is on the printed step in its context (arXiv v3).

The substitution into Prop. 2.1 gives exactly the printed right-hand side:
lambda_0(g - barg)(barX_N) + eta - bareta = g(barX_N) - barY_N, and the f, b, sigma terms become
coefficient(barTheta_i) - coefficient(hatTheta_i). (Typo: a missing bracket in the sigma term.)

Witness: —
Verdict: holds as printed
Disagreements with the author's review (shown 2026-11-13T16:32:36Z): None. The author stage records no account, review or correspondence for this step (no Lean is linked; scope proof-step).
