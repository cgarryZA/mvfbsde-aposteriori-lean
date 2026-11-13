### RSZ:sec3:eff-A-isometry: RSZ:sec3:eff-A-isometry
Pins: manuscript RSZ 2007.07731v3; project 594e7dcfeb16374b52c1e42d9fc5de93e519d5bf; source 0d7bb1a8890f54e6f61e64c8d3d29179a180950e678313bd9c3ea4446540606a
Reviewer: llm:claude-auditor-ad (model, claude-auditor-ad, self-declared); 2026-11-13T16:33:29Z; same model family as the author: unknown
Phase 1 specification (locked 2026-11-13T16:29:40Z):
# Reading of step:RSZ:sec3:eff-A-isometry (my interpretation)

Context (my reading). Proof of Theorem 3.1 (efficiency, l.1645-2044), hypothesis only (H.1(2)) (Lipschitz) and existence of a solution (X,Y,Z,M) in S_N; hat-tuple arbitrary in S_N; delta = hat minus solution; delta phi(t) = phi(t, hatTheta_t, law) - phi(t, Theta_t, law); C depends on T, L only. A_i, B_i are defined in (3.2'), l.1715-1753.

Passage l.1805-1816: second inequality of the A_i chain. Claim: the previous bound is <=
C(max_i E|dX_i|^2 + T E[sum_{j<=i} |db(t_j)|^2 tau] + sum_{j<=i} E|dsigma(t_j) dW_j|^2).
Check: dX terms <= 2 max. Drift: (sum_{j<=i} |db_j| tau)^2 <= (i+1)tau sum |db_j|^2 tau <= T sum.
Martingale part: E|sum_j u_j|^2 = sum_j E|u_j|^2 for u_j = dsigma(t_j) dW_j needs the cross terms
E<u_j, u_k> = E<u_j, dsigma_k E_k[dW_k]> = 0 for j < k, i.e. dsigma(t_k) F_{t_k}-measurable. Theta,
hatTheta are adapted, but dsigma(t_k) = sigma(t_k, hatTheta_k, .) - sigma(t_k, Theta_k, .) is
adapted only if sigma is adapted at every argument; Theorem 3.1 assumes only (H.1(2)) and (H.1)
never states it (the proof names 'the adaptedness of coefficients' as a premise).
Necessity: N steps, xi0 = 0, b = f = g = 0, sigma(omega,t,x,..) = kappa(omega) x with kappa =
1{dW_j > 0 for all j} (F_T-measurable, |kappa| <= 1, so L = 1). The solution is Theta = 0, M = 0;
take hatX = 1, hatY = hatZ = 0. Then dsigma_j = kappa and E|sum_j kappa dW_j|^2 /
sum_j E|kappa dW_j|^2 grows like N (about 2N/pi for Gaussian increments): no N-uniform C.
My expected judgment: holds only under the unstated adaptedness of sigma at every argument.

Comparison (verdict recorded 2026-11-13T16:32:09Z):
No Lean is linked to this step; the verdict is on the printed step in its context (arXiv v3).

Drift: (sum_{j<=i} |db_j| tau)^2 <= T sum |db_j|^2 tau. dX terms <= 2 max.
Martingale part: E|sum_j dsigma_j dW_j|^2 = sum_j E|dsigma_j dW_j|^2 needs the cross terms to vanish,
which needs dsigma(t_k) F_{t_k}-measurable; the states are adapted, the coefficients need not be.

ASSUMPTION-DEPENDENT. The step holds if the coefficients b, sigma, f are adapted at every argument (omega -> phi(omega, t, x, y, z, mu) F_t-measurable for each fixed t, x, y, z, mu, or progressively measurable). The paper uses this (l.1785 names 'the adaptedness of coefficients') but (H.1) does not state it: (H.1) gives joint measurability and adaptedness only at the argument (0, delta_0). Theorem 3.1 assumes only (H.1(2)). Without adaptedness the step fails: xi_0 = 0,
b = f = g = 0, sigma(omega,t,x,...) = kappa(omega) x with kappa = 1{dW_j > 0 for all j < N}
(F_T-measurable, L = 1); the solution is Theta = 0, M = 0 (it exists for any such kappa); take
hatX = 1, hatY = hatZ = 0, so dsigma_j = kappa. Then E|sum_j kappa dW_j|^2 / sum_j E|kappa dW_j|^2
grows like 2N/pi for Gaussian increments, so no constant depending only on T and L works.

Witness: —
Verdict: holds, with a gap in the argument — ASSUMPTION-DEPENDENT. The step holds if the coefficients b, sigma, f are adapted at every argument (omega -> phi(omega, t, x, y, z, mu) F_t-measurable for each fixed t, x, y, z, mu, or progressively measurable). The paper uses this (l.1785 names 'the adaptedness of coefficients') but (H.1) does not state it: (H.1) gives joint measurability and adaptedness only at the argument (0, delta_0). Theorem 3.1 assumes only (H.1(2)). Without adaptedness the step fails: xi_0 = 0,
b = f = g = 0, sigma(omega,t,x,...) = kappa(omega) x with kappa = 1{dW_j > 0 for all j < N}
(F_T-measurable, L = 1); the solution is Theta = 0, M = 0 (it exists for any such kappa); take
hatX = 1, hatY = hatZ = 0, so dsigma_j = kappa. Then E|sum_j kappa dW_j|^2 / sum_j E|kappa dW_j|^2
grows like 2N/pi for Gaussian increments, so no constant depending only on T and L works.

Disagreements with the author's review (shown 2026-11-13T16:32:29Z): None. The author stage records no account, review or correspondence for this step (no Lean is linked; scope proof-step). audit/READINGS.md row 13 agrees: coefficient adaptedness is used by the proofs but not stated in (H.1).
