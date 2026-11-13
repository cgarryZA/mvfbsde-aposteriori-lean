### RSZ:appA2:case1: RSZ:appA2:case1
Pins: manuscript RSZ 2007.07731v3; project 594e7dcfeb16374b52c1e42d9fc5de93e519d5bf; source 9d497d99e6eee5c34f41d7f89cb426719695159f8ab1085e61ce98893a4418a5
Reviewer: llm:claude-auditor-ae (model, claude-auditor-ae, self-declared); 2026-11-13T16:36:43Z; same model family as the author: unknown
Phase 1 specification (locked 2026-11-13T16:33:41Z):
Reviewer's own interpretation (pass 1, before any Lean was shown).

Proof of Prop 4.1, case m<n or m=n with beta1>0: Lemma A.3 gives, for all eps>0 and large N, sum E[|dY|^2 + |dZ|^2]tau <= eps sum E|dX|^2 tau + C_eps(omega^2 + R_pi + tau^{1/2} sum E|dX|^2 tau + tau^{1/2}E|M^pi_N|^2); then conclude by (eq:time_error_X) then (eq:time_error_YZ). My check: |G^*x| >= c|x|, take eps1 = beta1 c^2/2, absorb C tau^{1/2} sum E(|dY|^2+|dZ|^2)tau for large N, drop the nonnegative alpha, beta2 terms; then the two-step absorption closes (the tau^{1/2}E|M_N|^2 term absorbed into the left side of (time_error_YZ) for large N). Holds.

Comparison (verdict recorded 2026-11-13T16:34:59Z):
No Lean is linked to this step (review show: no declarations), so the verdict is on the printed step in its context, judged with the proof's earlier displays as premises.

Proof of Prop 4.1, case m<n or m=n with beta1>0: Lemma A.3 gives, for all eps>0 and large N, sum E[|dY|^2 + |dZ|^2]tau <= eps sum E|dX|^2 tau + C_eps(omega^2 + R_pi + tau^{1/2} sum E|dX|^2 tau + tau^{1/2}E|M^pi_N|^2); then conclude by (eq:time_error_X) then (eq:time_error_YZ). My check: |G^*x| >= c|x|, take eps1 = beta1 c^2/2, absorb C tau^{1/2} sum E(|dY|^2+|dZ|^2)tau for large N, drop the nonnegative alpha, beta2 terms; then the two-step absorption closes (the tau^{1/2}E|M_N|^2 term absorbed into the left side of (time_error_YZ) for large N). Holds.

Witness: —
Verdict: holds as printed
Disagreements with the author's review (shown 2026-11-13T16:35:55Z): None. The author's review stage shows no account of this step (no Lean linked, no route, no earlier step review); the only recorded items are source-region placement findings, which do not bear on whether the step holds.
