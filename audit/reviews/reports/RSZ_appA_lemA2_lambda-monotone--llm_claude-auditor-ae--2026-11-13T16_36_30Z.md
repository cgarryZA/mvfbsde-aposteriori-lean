### RSZ:appA:lemA2:lambda-monotone: RSZ:appA:lemA2:lambda-monotone
Pins: manuscript RSZ 2007.07731v3; project 594e7dcfeb16374b52c1e42d9fc5de93e519d5bf; source e94f2d802d15dc36f36427f1781eb741d53d61f2544a8120e6992f9c66b97ae2
Reviewer: llm:claude-auditor-ae (model, claude-auditor-ae, self-declared); 2026-11-13T16:36:30Z; same model family as the author: unknown
Phase 1 specification (locked 2026-11-13T16:33:29Z):
Reviewer's own interpretation (pass 1, before any Lean was shown).

Proof of Lemma A.2: 'for each lambda in [0,1) the coefficients (b^l, sigma^l, -f^l) satisfy (H.1(1)) with the same G, beta_1, beta_2'. My reading: the blended generator (b^l, sigma^l, f^l) satisfies the monotonicity inequality (2.2). Check: the linear part (-b1 G^*y, -b1 G^*z, b2 G x) gives exactly -b1(E|G^*dY|^2+E|G^*dZ|^2) - b2 E|G dX|^2; a convex combination with (b,sigma,f) keeps the inequality. The proof gives no computation; '-f^l' read literally (substituting -f^l for f in (H.1(1))) would flip the sign of the f-term and be false for lambda=0, beta_2>0, so it must be read as naming the field that enters (2.2) with a minus sign. lambda0 = 1, used later, is (H.1(1)) itself.

Comparison (verdict recorded 2026-11-13T16:34:47Z):
No Lean is linked to this step (review show: no declarations), so the verdict is on the printed step in its context, judged with the proof's earlier displays as premises.

Proof of Lemma A.2: 'for each lambda in [0,1) the coefficients (b^l, sigma^l, -f^l) satisfy (H.1(1)) with the same G, beta_1, beta_2'. My reading: the blended generator (b^l, sigma^l, f^l) satisfies the monotonicity inequality (2.2). Check: the linear part (-b1 G^*y, -b1 G^*z, b2 G x) gives exactly -b1(E|G^*dY|^2+E|G^*dZ|^2) - b2 E|G dX|^2; a convex combination with (b,sigma,f) keeps the inequality. The proof gives no computation; '-f^l' read literally (substituting -f^l for f in (H.1(1))) would flip the sign of the f-term and be false for lambda=0, beta_2>0, so it must be read as naming the field that enters (2.2) with a minus sign. lambda0 = 1, used later, is (H.1(1)) itself.

Witness: —
Verdict: holds, with a gap in the argument — The omitted argument: for the linear part the left side of (2.2) equals -b1(E|G^*dY|^2+E|G^*dZ|^2) - b2 E|G dX|^2 exactly, and the left side of (2.2) is affine in the coefficients, so the convex combination with weight lambda keeps the bound. Notational slip: '(b^l, sigma^l, -f^l)' must be read as the generator (b^l, sigma^l, f^l) (the minus sign is the one already in (2.2)); substituting -f^l for f literally gives a false claim for lambda = 0, beta_2 > 0. The case lambda0 = 1, which the summation step also needs, is (H.1(1)) itself, though the sentence says [0,1).

Disagreements with the author's review (shown 2026-11-13T16:35:19Z): None. The author's review stage shows no account of this step (no Lean linked, no route, no earlier step review); the only recorded items are source-region placement findings, which do not bear on whether the step holds.
