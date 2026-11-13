### RSZ:eq:MV-fbsde_tilde_m>n: RSZ:eq:MV-fbsde_tilde_m>n
Pins: manuscript RSZ 2007.07731v3; project 594e7dcfeb16374b52c1e42d9fc5de93e519d5bf; source cf6ff083368eff5033c67a04d0a2acdc4f73d859c93c73adff837e3e817f8db2
Reviewer: llm:claude-auditor-ae (model, claude-auditor-ae, self-declared); 2026-11-13T16:36:38Z; same model family as the author: unknown
Phase 1 specification (locked 2026-11-13T16:33:36Z):
Reviewer's own interpretation (pass 1, before any Lean was shown).

Proof of Lemma 2.4, case m >= n: with Pi' = I - G(G^*G)^{-1}G^*, (barY,barZ,barM) (barM strongly orthogonal to W) solves Delta barY = -Pi' gamma tau + barZ dW + Delta barM, barY_N = Pi' eta; if tilde solves the reduced system, then X = tildeX, (Y,Z,M) = G(G^*G)^{-1}(tildeY,tildeZ,tildeM) + (barY,barZ,barM) solves (2.4), lambda=0, 'note G^*barY = G^*barZ = G^*barM = 0'. My check: the algebra is right given G^*bar(.) = 0. That fact is not immediate from the BSDeltaE (it holds for the solution built by projecting a solution, or by uniqueness of the one-step decomposition applied to G^*barY, which solves the homogeneous equation), and it needs barM_0 = 0 (also needed for M_0 = 0, i.e. (X,Y,Z,M) in S_N), which the text does not state.

Comparison (verdict recorded 2026-11-13T16:34:55Z):
No Lean is linked to this step (review show: no declarations), so the verdict is on the printed step in its context, judged with the proof's earlier displays as premises.

Proof of Lemma 2.4, case m >= n: with Pi' = I - G(G^*G)^{-1}G^*, (barY,barZ,barM) (barM strongly orthogonal to W) solves Delta barY = -Pi' gamma tau + barZ dW + Delta barM, barY_N = Pi' eta; if tilde solves the reduced system, then X = tildeX, (Y,Z,M) = G(G^*G)^{-1}(tildeY,tildeZ,tildeM) + (barY,barZ,barM) solves (2.4), lambda=0, 'note G^*barY = G^*barZ = G^*barM = 0'. My check: the algebra is right given G^*bar(.) = 0. That fact is not immediate from the BSDeltaE (it holds for the solution built by projecting a solution, or by uniqueness of the one-step decomposition applied to G^*barY, which solves the homogeneous equation), and it needs barM_0 = 0 (also needed for M_0 = 0, i.e. (X,Y,Z,M) in S_N), which the text does not state.

Witness: —
Verdict: holds, with a gap in the argument — Omitted: (i) barM_0 = 0 is needed for M_0 = 0 (membership of S_N) and for G^*barM = 0, and is not stated; (ii) G^*barY = G^*barZ = G^*barM = 0 is asserted without argument; it follows since G^*barY solves the homogeneous BSDeltaE with zero terminal value, so backward induction with E_i and E_i[. dW^*] gives G^*barY = 0, G^*barZ = 0 and then G^*Delta barM = 0. With these the reduction is correct: G^*Y = tildeY, G^*Z = tildeZ, the backward equation and terminal condition follow from G(G^*G)^{-1}G^* + Pi' = I.

Disagreements with the author's review (shown 2026-11-13T16:35:42Z): None. The author's review stage shows no account of this step (no Lean linked, no route, no earlier step review); the only recorded items are source-region placement findings, which do not bear on whether the step holds.
