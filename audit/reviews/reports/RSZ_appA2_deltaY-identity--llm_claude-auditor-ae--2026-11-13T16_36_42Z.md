### RSZ:appA2:deltaY-identity: RSZ:appA2:deltaY-identity
Pins: manuscript RSZ 2007.07731v3; project 594e7dcfeb16374b52c1e42d9fc5de93e519d5bf; source 86bffbdb9033b89a25bf7d1c8b3496e0589af893f5ee47a21e2c2ed4a9873056
Reviewer: llm:claude-auditor-ae (model, claude-auditor-ae, self-declared); 2026-11-13T16:36:42Z; same model family as the author: unknown
Phase 1 specification (locked 2026-11-13T16:33:40Z):
Reviewer's own interpretation (pass 1, before any Lean was shown).

Proof of Prop 4.1: from (eq:difference_bwd) and the product formula, E|dY_i|^2 + sum_{j>=i}E[int|Z - Z^pi_j|^2 + |Delta M^pi_j|^2] = E|dY_N|^2 + sum E<2dY_j - F_j, F_j> + sum E<F_j, S_j>, F_j = int(f - f^pi)dt, S_j = int(Z - Z^pi)dW - Delta M^pi. My check: |dY_{j+1}|^2 - |dY_j|^2 = <2dY_j + D, D>, D = -F + S, so the cross term is -2<F,S>, giving +2 sum E<F,S> on the right, not +1 sum E<F,S>. In discrete Appendix A this term had mean 0, here it does not (F involves f(t) for t > t_j). Counterexample: n=m=d=1, b=0, sigma=1, f=x, g=x (H.1 with G=1, alpha=beta2=1, beta1=0): dY_j = 0 for all j, Z_t = 1+T-t, Z^pi_j = 1+T-t_{j+1}, M^pi = 0; LHS = tau^3/3 per step, printed RHS = -E F^2 + E[FS] = 0, corrected = tau^3/3.

Comparison (verdict recorded 2026-11-13T16:34:58Z):
No Lean is linked to this step (review show: no declarations), so the verdict is on the printed step in its context, judged with the proof's earlier displays as premises.

Proof of Prop 4.1: from (eq:difference_bwd) and the product formula, E|dY_i|^2 + sum_{j>=i}E[int|Z - Z^pi_j|^2 + |Delta M^pi_j|^2] = E|dY_N|^2 + sum E<2dY_j - F_j, F_j> + sum E<F_j, S_j>, F_j = int(f - f^pi)dt, S_j = int(Z - Z^pi)dW - Delta M^pi. My check: |dY_{j+1}|^2 - |dY_j|^2 = <2dY_j + D, D>, D = -F + S, so the cross term is -2<F,S>, giving +2 sum E<F,S> on the right, not +1 sum E<F,S>. In discrete Appendix A this term had mean 0, here it does not (F involves f(t) for t > t_j). Counterexample: n=m=d=1, b=0, sigma=1, f=x, g=x (H.1 with G=1, alpha=beta2=1, beta1=0): dY_j = 0 for all j, Z_t = 1+T-t, Z^pi_j = 1+T-t_{j+1}, M^pi = 0; LHS = tau^3/3 per step, printed RHS = -E F^2 + E[FS] = 0, corrected = tau^3/3.

Witness: —
Verdict: false as printed — The coefficient of the last sum must be 2. Expanding |dY_{j+1}|^2 - |dY_j|^2 = <2dY_j + D, D> with D = -F_j + S_j gives -2<F_j,S_j>, so the identity is E|dY_i|^2 + sum(E int|Z - Z^pi|^2 + E|Delta M^pi|^2) = E|dY_N|^2 + sum E<2dY_j - F_j, F_j> + 2 sum E<F_j, S_j>. Counterexample to the printed form (a valid instance of (H.1)-(H.2)): n=m=d=1, b=0, sigma=1, f(t,x,y,z,mu)=x, g(x,nu)=x, G=1, alpha=beta_2=1, beta_1=0. Then X = X^pi = xi_0 + W on the grid, Y_t = (1+T-t)X_t, Z_t = 1+T-t, Y^pi_j = (1+T-t_j)X_j, Z^pi_j = 1+T-t_{j+1}, M^pi = 0, so dY_j = 0 for every j, F_j = int (W_t - W_{t_j})dt, S_j = int (t_{j+1}-t)dW_t. Per step the left side is tau^3/3, while -E F_j^2 + E[F_j S_j] = -tau^3/3 + tau^3/3 = 0 (numerics/checks.py, item 2). Repair: factor 2; the subsequent Young bound (deltaY-cross) absorbs it, so the proof is unaffected.

Disagreements with the author's review (shown 2026-11-13T16:35:52Z): None. The author's review stage shows no account of this step (no Lean linked, no route, no earlier step review); the only recorded items are source-region placement findings, which do not bear on whether the step holds.
