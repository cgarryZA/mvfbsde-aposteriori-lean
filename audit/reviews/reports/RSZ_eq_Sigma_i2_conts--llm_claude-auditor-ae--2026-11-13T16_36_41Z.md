### RSZ:eq:Sigma_i2_conts: Equation (A.24)
Pins: manuscript RSZ 2007.07731v3; project 594e7dcfeb16374b52c1e42d9fc5de93e519d5bf; source a258d6f34b03937d868e0df9cf6c8fd44a2e832d47d263d4d567daf2b3b01b84
Reviewer: llm:claude-auditor-ae (model, claude-auditor-ae, self-declared); 2026-11-13T16:36:41Z; same model family as the author: unknown
Phase 1 specification (locked 2026-11-13T16:33:39Z):
Reviewer's own interpretation (pass 1, before any Lean was shown).

Proof of Lemma A.3, (eq:Sigma_i2_conts): Hoelder (|int u|^2 <= tau int |u|^2), E int <Z_t - barZ_i, dZ_i>dt = 0, Lipschitz and (H.2) give Sigma_{i,2} <= (tau^{1/2}/4) E int |G(b - bar b)|^2 + tau^{1/2} E[int(|Z - barZ|^2 + |dZ_i|^2) + |Delta M^pi|^2] <= C tau^{1/2}(omega^2 tau + E int|Theta - barTheta|^2 + E|dZ|^2 tau + E|Delta M|^2). My check: dZ_i = barZ_i - Z^pi_i is F_{t_i}-measurable (no coefficient assumption), so the Pythagoras split is exact. Holds.

Comparison (verdict recorded 2026-11-13T16:34:57Z):
No Lean is linked to this step (review show: no declarations), so the verdict is on the printed step in its context, judged with the proof's earlier displays as premises.

Proof of Lemma A.3, (eq:Sigma_i2_conts): Hoelder (|int u|^2 <= tau int |u|^2), E int <Z_t - barZ_i, dZ_i>dt = 0, Lipschitz and (H.2) give Sigma_{i,2} <= (tau^{1/2}/4) E int |G(b - bar b)|^2 + tau^{1/2} E[int(|Z - barZ|^2 + |dZ_i|^2) + |Delta M^pi|^2] <= C tau^{1/2}(omega^2 tau + E int|Theta - barTheta|^2 + E|dZ|^2 tau + E|Delta M|^2). My check: dZ_i = barZ_i - Z^pi_i is F_{t_i}-measurable (no coefficient assumption), so the Pythagoras split is exact. Holds.

Witness: —
Verdict: holds as printed
Disagreements with the author's review (shown 2026-11-13T16:35:49Z): None. The author's review stage shows no account of this step (no Lean linked, no route, no earlier step review); the only recorded items are source-region placement findings, which do not bear on whether the step holds.
