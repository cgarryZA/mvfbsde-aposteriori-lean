### RSZ:sec4:thm42-step-residual-identity: RSZ:sec4:thm42-step-residual-identity
Pins: manuscript RSZ 2007.07731v3; project 594e7dcfeb16374b52c1e42d9fc5de93e519d5bf; source 465e125c64f7c703778f2b8559260343cf597cbf8bb2c5f1b9c2ccc75e6c1d6b
Reviewer: llm:claude-auditor-ad (model, claude-auditor-ad, self-declared); 2026-11-13T16:33:34Z; same model family as the author: unknown
Phase 1 specification (locked 2026-11-13T16:29:46Z):
# Reading of step:RSZ:sec4:thm42-step-residual-identity (my interpretation)

Context (my reading). Section 4: W a d-dimensional Brownian motion, F the augmented filtration of W and F_0; (H.1) and (H.2) (modulus omega-bar, l.2418-2429); (X,Y,Z) the solution of the continuous MV-FBSDE (1.1); err (4.2) l.2486-2512 (max over i<N and t in [t_i,t_{i+1}] of E|X_t - hatX_i|^2 + E|Y_t - hatY_i|^2, plus sum of E int |Z_t - hatZ_i|^2 dt; note: hatX_N, hatY_N never enter err), err_pi (4.3) (max over i in {0..N}, so it includes hatX_N, hatY_N; with barZ_i = (1/tau) E_i int Z), R_pi (4.4'), Theorem 4.2 (l.2725-2771) with (4.4) err <= C(om^2 + R + E_pi) and (4.5) E_pi <= C(om^2 + R + err), both also with err_pi. hat-triple in S^0_N.

Passage l.2849-2896. Claim: by (1.1), E_pi = E|dX_0|^2 + E|dY_N - (g(hatX_N) - g(X_T))|^2 +
max E|dX_{i+1} - dX_0 - sum_j int_{t_j}^{t_{j+1}}((hatb(t_j) - b(t))dt + (hatsigma(t_j) -
sigma(t))dW_t)|^2 + max [|dY_{i+1} - dY_0 + sum int((hatf(t_j) - f(t))dt - (hatZ_j - Z_t)dW_t)|^2],
dX = hatX - X at grid times.
Check: X_{t_{i+1}} - X_0 = int b dt + int sigma dW; int_{t_j}^{t_{j+1}} hatb(t_j) dt = hatb_j tau,
int hatsigma(t_j) dW = hatsigma_j dW_j (an Ito integral only if hatsigma(t_j) is
F_{t_j}-measurable; as an identity read it as hatsigma_j dW_j); X_0 = xi_0; Y_T = g(X_T); Y_{t_{i+1}}
- Y_0 = -int f + int Z dW. The last term lacks the expectation (typesetting slip, as in (3.2')).
My expected judgment: holds, with a gap (missing expectation).

Comparison (verdict recorded 2026-11-13T16:32:13Z):
No Lean is linked to this step; the verdict is on the printed step in its context (arXiv v3).

Subtracting the integrated forms of (1.1) at grid
times (X_0 = xi_0, Y_T = g(X_T, law)) from the residuals of (1.2) gives the identity, reading
int_{t_j}^{t_{j+1}} hatsigma(t_j) dW_t as hatsigma(t_j) dW_j.

Gap (typesetting): the last term lacks the expectation, as in (3.2'); with E restored the
identity holds. The stochastic integral of hatsigma(t_j) is an Ito integral only if hatsigma(t_j)
is F_{t_j}-measurable (adaptedness, see thm42-step-A1); as an algebraic identity it holds with the
pathwise reading above.

Witness: —
Verdict: holds, with a gap in the argument — Gap (typesetting): the last term lacks the expectation, as in (3.2'); with E restored the
identity holds. The stochastic integral of hatsigma(t_j) is an Ito integral only if hatsigma(t_j)
is F_{t_j}-measurable (adaptedness, see thm42-step-A1); as an algebraic identity it holds with the
pathwise reading above.

Disagreements with the author's review (shown 2026-11-13T16:32:41Z): None. The author stage records no account, review or correspondence for this step (no Lean is linked; scope proof-step). audit/READINGS.md does not mention the missing expectation sign in (3.4) / the residual identity; not a disagreement.
