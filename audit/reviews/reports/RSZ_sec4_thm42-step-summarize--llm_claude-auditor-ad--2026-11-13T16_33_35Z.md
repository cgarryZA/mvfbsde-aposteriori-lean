### RSZ:sec4:thm42-step-summarize: RSZ:sec4:thm42-step-summarize
Pins: manuscript RSZ 2007.07731v3; project 594e7dcfeb16374b52c1e42d9fc5de93e519d5bf; source cb703959712c73980553c358202a51e7813c1d9ab463a31d9780da63c47a721b
Reviewer: llm:claude-auditor-ad (model, claude-auditor-ad, self-declared); 2026-11-13T16:33:35Z; same model family as the author: unknown
Phase 1 specification (locked 2026-11-13T16:29:47Z):
# Reading of step:RSZ:sec4:thm42-step-summarize (my interpretation)

Context (my reading). Section 4: W a d-dimensional Brownian motion, F the augmented filtration of W and F_0; (H.1) and (H.2) (modulus omega-bar, l.2418-2429); (X,Y,Z) the solution of the continuous MV-FBSDE (1.1); err (4.2) l.2486-2512 (max over i<N and t in [t_i,t_{i+1}] of E|X_t - hatX_i|^2 + E|Y_t - hatY_i|^2, plus sum of E int |Z_t - hatZ_i|^2 dt; note: hatX_N, hatY_N never enter err), err_pi (4.3) (max over i in {0..N}, so it includes hatX_N, hatY_N; with barZ_i = (1/tau) E_i int Z), R_pi (4.4'), Theorem 4.2 (l.2725-2771) with (4.4) err <= C(om^2 + R + E_pi) and (4.5) E_pi <= C(om^2 + R + err), both also with err_pi. hat-triple in S^0_N.

Passage l.2996-2997. Claim: the estimates above give (4.5) for err: E_pi <= C(om(tau)^2 + R_pi +
err).
Check: from lipschitz-g, E_pi <= C(max_{i in 0..N} E|dX_i|^2 + max_{i in 0..N} E|dY_i|^2 +
max(A + B)); A, B are bounded by C(om^2 + R + err). Remaining: max_{i<=N} E|hatX_i - X_{t_i}|^2.
For i < N it is <= err (t = t_i). For i = N: E|hatX_N - X_T|^2 and E|hatY_N - Y_T|^2 are not
bounded by err, which never contains hatX_N or hatY_N (the t = t_N term of err pairs X_T with
hatX_{N-1}).
Counterexample to (4.5) for err (hence to this step): n = m = d = 1, G = 1, b = -y, sigma = -z,
f = x, g = x (monotone with alpha = beta1 = beta2 = 1, L = 1, (H.1(3)) holds), no time dependence
so om = 0 satisfies (H.2); xi_0 = 0, so (X,Y,Z) = 0 and R_pi = 0. Take hatX_i = hatY_i = hatZ_i =
0 for i < N, hatX_N = 1, hatY_N = 0 (adapted, piecewise constant: in S^0_N). Then err = 0 and
E_pi >= E|hatY_N - g(hatX_N)|^2 + E|hatX_N - hatX_0 - 0|^2 = 2 > 0 = C(om^2 + R + err), for
every N and C.
Repair: prove (4.5) for err_pi instead (max over i <= N): A, B are bounded by C(om^2 + R +
err_pi) after splitting Theta_t - hatTheta_j through Theta_{t_j} and barZ_j; then (4.5) holds
for err_pi; or add max E|X_T - hatX_N|^2 + E|Y_T - hatY_N|^2 to err.
My expected judgment: false as printed.

Comparison (verdict recorded 2026-11-13T16:32:15Z):
No Lean is linked to this step; the verdict is on the printed step in its context (arXiv v3).

From thm42-step-lipschitz-g, E_pi <= C(max_{i<=N} E|dX_i|^2 +
max_{i<=N} E|dY_i|^2 + max(A + B)), and A, B are bounded by C(omega^2 + R + err). The remaining
terms at i = N, E|hatX_N - X_T|^2 and E|hatY_N - Y_T|^2, are not bounded by err, which never
involves hatX_N or hatY_N (its t = t_N term pairs X_T with hatX_{N-1}). So (4.5) for err does not
follow, and it is false.

Counterexample to (4.5) with err (all hypotheses of Theorem 4.2 hold): n = m = d = 1, G = 1,
b = -y, sigma = -z, f = x, g = x (monotone with alpha = beta_1 = beta_2 = 1, L = 1, (H.1(3))
holds), no time dependence so omega = 0 satisfies (H.2); xi_0 = 0, so (X,Y,Z) = 0 and R_pi = 0.
Take hatX_i = hatY_i = hatZ_i = 0 for i < N and hatX_N = 1, hatY_N = 0 (adapted, constant on each
[t_i, t_{i+1}): in S^0_N). Then err = 0 while E_pi >= E|hatY_N - g(hatX_N)|^2 + E|hatX_N - hatX_0|^2
= 2, for every N and every C. Repair: state and prove (4.5) for err_pi (maximum over i <= N); the
A, B bounds then go through with Theta_t - hatTheta_j split through Theta_{t_j} and barZ_j, giving
E_pi <= C(omega^2 + R_pi + err_pi); or add max(E|X_T - hatX_N|^2 + E|Y_T - hatY_N|^2) to err.

Witness: —
Verdict: false as printed — Counterexample to (4.5) with err (all hypotheses of Theorem 4.2 hold): n = m = d = 1, G = 1,
b = -y, sigma = -z, f = x, g = x (monotone with alpha = beta_1 = beta_2 = 1, L = 1, (H.1(3))
holds), no time dependence so omega = 0 satisfies (H.2); xi_0 = 0, so (X,Y,Z) = 0 and R_pi = 0.
Take hatX_i = hatY_i = hatZ_i = 0 for i < N and hatX_N = 1, hatY_N = 0 (adapted, constant on each
[t_i, t_{i+1}): in S^0_N). Then err = 0 while E_pi >= E|hatY_N - g(hatX_N)|^2 + E|hatX_N - hatX_0|^2
= 2, for every N and every C. Repair: state and prove (4.5) for err_pi (maximum over i <= N); the
A, B bounds then go through with Theta_t - hatTheta_j split through Theta_{t_j} and barZ_j, giving
E_pi <= C(omega^2 + R_pi + err_pi); or add max(E|X_T - hatX_N|^2 + E|Y_T - hatY_N|^2) to err.

Disagreements with the author's review (shown 2026-11-13T16:32:46Z): None. The author stage records no account, review or correspondence for this step (no Lean is linked; scope proof-step). audit/READINGS.md row 53 agrees: hatX_N, hatY_N never enter ERR, which is why the bound of the estimator by ERR fails.
