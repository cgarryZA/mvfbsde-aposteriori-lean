### RSZ:eq:DeltaGXY_N_conts: Equation (A.20)
Pins: manuscript RSZ 2007.07731v3; project 594e7dcfeb16374b52c1e42d9fc5de93e519d5bf; source 123c270ca55cce70be10d56684bd6e7534d6602cc7b546eb00616275f9a3fb49
Reviewer: llm:claude-auditor-ae (model, claude-auditor-ae, self-declared); 2026-11-13T16:36:40Z; same model family as the author: unknown
Phase 1 specification (locked 2026-11-13T16:33:38Z):
Reviewer's own interpretation (pass 1, before any Lean was shown).

Proof of Lemma A.3, (eq:DeltaGXY_N_conts): with dX_0 = 0, dY_N = g(X_N) - g(X^pi_N) and the Ito isometry, E<G dX_N, g diff> = sum E Delta<GdX,dY>_i = sum E[int(<G^*dY_i, b - b^pi> + <G dX_i, -(f - f^pi)> + <G^*(Z_t - Z^pi_i), sigma(t) - sigma^pi(t_i)>)dt] + sum Sigma_i, with Sigma_i the three listed cross terms. My check: the expansion has a further cross term E<int G(sigma - sigma^pi)dW, -Delta M^pi_i> which is dropped without comment; it vanishes because M^pi is strongly orthogonal to W (in the Brownian filtration of Section 4 the piecewise-constant martingale M^pi is in fact 0). The mean-zero terms with dY_i, dX_i against dW and Delta M^pi are correct.

Comparison (verdict recorded 2026-11-13T16:34:56Z):
No Lean is linked to this step (review show: no declarations), so the verdict is on the printed step in its context, judged with the proof's earlier displays as premises.

Proof of Lemma A.3, (eq:DeltaGXY_N_conts): with dX_0 = 0, dY_N = g(X_N) - g(X^pi_N) and the Ito isometry, E<G dX_N, g diff> = sum E Delta<GdX,dY>_i = sum E[int(<G^*dY_i, b - b^pi> + <G dX_i, -(f - f^pi)> + <G^*(Z_t - Z^pi_i), sigma(t) - sigma^pi(t_i)>)dt] + sum Sigma_i, with Sigma_i the three listed cross terms. My check: the expansion has a further cross term E<int G(sigma - sigma^pi)dW, -Delta M^pi_i> which is dropped without comment; it vanishes because M^pi is strongly orthogonal to W (in the Brownian filtration of Section 4 the piecewise-constant martingale M^pi is in fact 0). The mean-zero terms with dY_i, dX_i against dW and Delta M^pi are correct.

Witness: —
Verdict: holds, with a gap in the argument — Omitted: the cross term E<int_{t_i}^{t_{i+1}} G(sigma(t)-sigma^pi(t_i))dW_t, -Delta M^pi_i> appears in E<G Delta dX, Delta dY> and is neither in Sigma_i nor mentioned. It vanishes: M^pi is strongly orthogonal to W (so orthogonal to stochastic integrals against W), and in the Brownian filtration of Section 4 a martingale constant between grid points is continuous, hence M^pi = M^pi_0 = 0. The rest (telescoping with dX_0 = 0, Ito isometry for the dW-dW term, vanishing means) is correct.

Disagreements with the author's review (shown 2026-11-13T16:35:46Z): None. The author's review stage shows no account of this step (no Lean linked, no route, no earlier step review); the only recorded items are source-region placement findings, which do not bear on whether the step holds.
