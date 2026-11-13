### RSZ:appA:stab:case1-lemmaA2: RSZ:appA:stab:case1-lemmaA2
Pins: manuscript RSZ 2007.07731v3; project 594e7dcfeb16374b52c1e42d9fc5de93e519d5bf; source 10119e41e5a814d9b28fde028c8d659b0cad0b9c625950781a05dbff6836d7e7
Reviewer: llm:claude-auditor-ae (model, claude-auditor-ae, self-declared); 2026-11-13T16:36:34Z; same model family as the author: unknown
Phase 1 specification (locked 2026-11-13T16:33:33Z):
Reviewer's own interpretation (pass 1, before any Lean was shown).

Proof of Prop 2.2, case 1: norm equivalence and Lemma A.2 with eps3 = beta1/2 give, for all eps1, eps2 > 0, sum E[|dY|^2+|dZ|^2]tau <= eps1 E|G^*dY_0|^2 + (C/eps1)E|dxi|^2 + eps2 E|GdX_N|^2 + (C/eps2) g-pert + sum E[eps2|GdX|^2 + C(1/eps2 + tau) f-pert + C((1+tau) b-pert + sigma-pert)]tau + C sum E|dTheta|^2 tau^2. My check: subtract eps3 terms, drop the nonnegative alpha- and beta2-terms, divide by beta1 c^2/2, rename eps1, eps2 (scaling only); valid for all eps1, eps2 > 0. Holds.

Comparison (verdict recorded 2026-11-13T16:34:51Z):
No Lean is linked to this step (review show: no declarations), so the verdict is on the printed step in its context, judged with the proof's earlier displays as premises.

Proof of Prop 2.2, case 1: norm equivalence and Lemma A.2 with eps3 = beta1/2 give, for all eps1, eps2 > 0, sum E[|dY|^2+|dZ|^2]tau <= eps1 E|G^*dY_0|^2 + (C/eps1)E|dxi|^2 + eps2 E|GdX_N|^2 + (C/eps2) g-pert + sum E[eps2|GdX|^2 + C(1/eps2 + tau) f-pert + C((1+tau) b-pert + sigma-pert)]tau + C sum E|dTheta|^2 tau^2. My check: subtract eps3 terms, drop the nonnegative alpha- and beta2-terms, divide by beta1 c^2/2, rename eps1, eps2 (scaling only); valid for all eps1, eps2 > 0. Holds.

Witness: —
Verdict: holds as printed
Disagreements with the author's review (shown 2026-11-13T16:35:31Z): None. The author's review stage shows no account of this step (no Lean linked, no route, no earlier step review); the only recorded items are source-region placement findings, which do not bear on whether the step holds.
