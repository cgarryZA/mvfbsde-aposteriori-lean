### RSZ:eq:time_error_YZ: Equation (A.28)
Pins: manuscript RSZ 2007.07731v3; project 594e7dcfeb16374b52c1e42d9fc5de93e519d5bf; source 3b220c1d0622586a75f94b7222f5823f8670cae169c9aff52447d3f1c33e0ef1
Reviewer: llm:claude-auditor-ae (model, claude-auditor-ae, self-declared); 2026-11-13T16:36:43Z; same model family as the author: unknown
Phase 1 specification (locked 2026-11-13T16:33:41Z):
Reviewer's own interpretation (pass 1, before any Lean was shown).

Proof of Prop 4.1, (eq:time_error_YZ): for all sufficiently large N, max E|dY|^2 + sum E|dZ|^2 tau + E|M^pi_N|^2 <= C(E|dY_N|^2 + sum E|dX|^2 tau + omega^2 + sum [int|Theta - barTheta|^2]) <= C(E|dX_N|^2 + sum E|dX|^2 tau + omega^2 + R_pi). My check: the argument (with the corrected factor 2 in the identity, absorbed by Young) works; E|dY_N|^2 <= C E|dX_N|^2 by Lipschitz of g. But the middle expression lacks the expectation in the last sum (sum [int ...] instead of sum E[int ...]): read literally it is a random bound. Typographical.

Comparison (verdict recorded 2026-11-13T16:34:59Z):
No Lean is linked to this step (review show: no declarations), so the verdict is on the printed step in its context, judged with the proof's earlier displays as premises.

Proof of Prop 4.1, (eq:time_error_YZ): for all sufficiently large N, max E|dY|^2 + sum E|dZ|^2 tau + E|M^pi_N|^2 <= C(E|dY_N|^2 + sum E|dX|^2 tau + omega^2 + sum [int|Theta - barTheta|^2]) <= C(E|dX_N|^2 + sum E|dX|^2 tau + omega^2 + R_pi). My check: the argument (with the corrected factor 2 in the identity, absorbed by Young) works; E|dY_N|^2 <= C E|dX_N|^2 by Lipschitz of g. But the middle expression lacks the expectation in the last sum (sum [int ...] instead of sum E[int ...]): read literally it is a random bound. Typographical.

Witness: —
Verdict: false as printed — Typographical. The middle member has sum_i [int |Theta_t - barTheta_i|^2 dt] without the expectation, so the first inequality bounds a number by a random variable and is false read literally. Repair: sum_i E[int ...]. With the repair the chain holds: the energy identity (with coefficient 2 on the cross sum, see deltaY-identity), the Young bound of deltaY-cross, absorption for small eps and tau, the Pythagoras identity, backward Gronwall, E|M^pi_N|^2 = sum E|Delta M^pi|^2, E|dY_N|^2 <= C E|dX_N|^2 and sum E int |Theta - barTheta|^2 <= max{T,1}R_pi.

Disagreements with the author's review (shown 2026-11-13T16:35:54Z): None. The author's review stage shows no account of this step (no Lean linked, no route, no earlier step review); the only recorded items are source-region placement findings, which do not bear on whether the step holds.
