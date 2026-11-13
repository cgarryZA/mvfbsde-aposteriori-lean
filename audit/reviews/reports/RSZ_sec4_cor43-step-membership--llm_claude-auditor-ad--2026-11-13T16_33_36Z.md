### RSZ:sec4:cor43-step-membership: RSZ:sec4:cor43-step-membership
Pins: manuscript RSZ 2007.07731v3; project 594e7dcfeb16374b52c1e42d9fc5de93e519d5bf; source 317c281268f3a6b204b41902d9722eb8fa5a1ea9a55ebb2de6528a448a444644
Reviewer: llm:claude-auditor-ad (model, claude-auditor-ad, self-declared); 2026-11-13T16:33:36Z; same model family as the author: unknown
Phase 1 specification (locked 2026-11-13T16:29:44Z):
# Reading of step:RSZ:sec4:cor43-step-membership (my interpretation)

Context (my reading). Section 4: W a d-dimensional Brownian motion, F the augmented filtration of W and F_0; (H.1) and (H.2) (modulus omega-bar, l.2418-2429); (X,Y,Z) the solution of the continuous MV-FBSDE (1.1); err (4.2) l.2486-2512 (max over i<N and t in [t_i,t_{i+1}] of E|X_t - hatX_i|^2 + E|Y_t - hatY_i|^2, plus sum of E int |Z_t - hatZ_i|^2 dt; note: hatX_N, hatY_N never enter err), err_pi (4.3) (max over i in {0..N}, so it includes hatX_N, hatY_N; with barZ_i = (1/tau) E_i int Z), R_pi (4.4'), Theorem 4.2 (l.2725-2771) with (4.4) err <= C(om^2 + R + E_pi) and (4.5) E_pi <= C(om^2 + R + err), both also with err_pi. hat-triple in S^0_N.

Passage l.3131-3138 (identical text for the three cor43 units; this one by its id: membership).
Claim: linear growth of (y_0, z_i), (H.1(2)), (H.1(3)) and (4.6) imply (hatX^{y,z}, hatY^{y,z},
hatZ^{y,z}) in S^0_N.
Check by induction: square integrability from linear growth, Lipschitz, integrability at zero
and E|s dW_i|^2 = tau E|s|^2 (for s F_{t_i}-measurable); adaptedness: hatX_{i+1} contains
b(t_i, hatTheta_i, law) and sigma(t_i, ...) dW_i, F_{t_{i+1}}-measurable only if b, sigma are
adapted at every argument (not in (H.1)); hatZ_N (value at T) is not specified by (4.6) and may
be set to 0. M^2 read as pointwise square integrable at grid times.
My expected judgment: holds only under the unstated adaptedness; trivial gap for hatZ_N.

Comparison (verdict recorded 2026-11-13T16:32:15Z):
No Lean is linked to this step; the verdict is on the printed step in its context (arXiv v3).

By induction, linear growth of y_0, z_i, Lipschitz continuity and
integrability at zero give square integrability of each hatX_i, hatY_i, hatZ_i, provided the
coefficient values at hatTheta_i are F_{t_i}-measurable (also needed for E|s dW_i|^2 = tau E|s|^2).

ASSUMPTION-DEPENDENT. The step holds if the coefficients b, sigma, f are adapted at every argument (omega -> phi(omega, t, x, y, z, mu) F_t-measurable for each fixed t, x, y, z, mu, or progressively measurable). The paper uses this (l.1785 names 'the adaptedness of coefficients') but (H.1) does not state it: (H.1) gives joint measurability and adaptedness only at the argument (0, delta_0). Without it hatX_{i+1} need not be F_{t_{i+1}}-measurable. Minor: (4.6) does not define
hatZ_N (the value at T); any choice, e.g. 0, gives an element of S^0_N, and nothing depends on it.
I read M^2 as square integrable at each grid time.

Witness: —
Verdict: holds, with a gap in the argument — ASSUMPTION-DEPENDENT. The step holds if the coefficients b, sigma, f are adapted at every argument (omega -> phi(omega, t, x, y, z, mu) F_t-measurable for each fixed t, x, y, z, mu, or progressively measurable). The paper uses this (l.1785 names 'the adaptedness of coefficients') but (H.1) does not state it: (H.1) gives joint measurability and adaptedness only at the argument (0, delta_0). Without it hatX_{i+1} need not be F_{t_{i+1}}-measurable. Minor: (4.6) does not define
hatZ_N (the value at T); any choice, e.g. 0, gives an element of S^0_N, and nothing depends on it.
I read M^2 as square integrable at each grid time.

Disagreements with the author's review (shown 2026-11-13T16:32:47Z): None. The author stage records no account, review or correspondence for this step (no Lean is linked; scope proof-step). audit/READINGS.md row 13 agrees: coefficient adaptedness is used by the proofs but not stated in (H.1).
