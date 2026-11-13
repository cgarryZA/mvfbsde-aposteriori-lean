### RSZ:sec4:rmk43-euler: MVFBSDE.PaperSpec.rmk43_euler
Pins: manuscript RSZ 2007.07731v3; project 594e7dcfeb16374b52c1e42d9fc5de93e519d5bf; hash ed839d34f480cba14cad7bbe8da239e7 (pl-fp-v1:3671814de7d088bb444098e112c00df89983316731458102299e54495751194e); source source=RSZ:sec4:rmk43-euler@1c9e2916fbba594be6ce535540833e2fc0ce6521b07967c591af8584ebe724b7
Reviewer: llm:claude-auditor-ab (model, claude-auditor-ab, self-declared); 2026-11-13T16:25:34Z; same model family as the author: unknown
Phase 1 specification (locked 2026-11-13T16:21:28Z):
# Reading (my interpretation): Remark 4.3 (arXiv v3), first display

Setting: Section 4 standing setting: W a d-dim Brownian motion, F the augmented filtration of
W and an independent F_0, generator (b,sigma,f,g) satisfying (H.1) (possibly random:
measurable on Omega x ...). Grid pi_N, tau_N = T/N. Deep BSDE scheme (eq:deep_fbsde_exp): for
measurable y_0: R^n -> R^m, z_i: R^n -> R^{m x d} (the trial class C, functions of linear
growth per Corollary 4.2's hypothesis), Xhat_0 = xi_0, Yhat_0 = y_0(Xhat_0),
Zhat_i = z_i(Xhat_i), explicit forward Euler steps for Xhat and Yhat with the true marginal
laws of (Xhat_i,Yhat_i,Zhat_i). (X^pi,Y^pi,Z^pi,M^pi) in S_N solves (eq:MV-fbsde_exp) on pi_N.

Claim 1 (first display): using only (H.1)(2) (Lipschitz, constant L), discrete Gronwall and
Xhat_0 = X^pi_0 = xi_0:
  max_{i in 0..N} ( E|Xhat_i - X^pi_i|^2 + E|Yhat_i - Y^pi_i|^2 )
    <= C { E|Yhat_0 - Y^pi_0|^2 + sum_{i<N} E|Zhat_i - Z^pi_i|^2 tau_N + E|M^pi_N|^2 }.
Quantifiers (my reading): C may depend on L and T only (the derivation uses only Lipschitz +
Gronwall); C must not depend on N, on (y_0,{z_i}) (the second display takes inf over C with C
outside) nor on xi_0 or the particular generator beyond L. Holds for every N (no "N large"
is needed for this step) and every (y_0,{z_i}) in C. Implicitly: Xhat, Yhat, Zhat square
integrable (linear growth of C functions + (H.1)(3)). The monotonicity (H.1)(1) is not used.

Claim 2 (second display): by Thm 3.1 (efficiency) and Prop 4.1, for all sufficiently large N
(Prop 4.1 is only for large N),
  inf_C E|Yhat_N - g(Xhat_N, law)|^2 = inf_C E_pi(Xhat,Yhat,Zhat)
    <= C ( omegabar(tau_N)^2 + R_pi(X,Y,Z) + inf_C { E|Yhat_0 - Y_0|^2
           + sum E|Zhat_i - Zbar_i|^2 tau_N } ),
Zbar_i = (1/tau_N) E_i[int_{t_i}^{t_{i+1}} Z ds], (X,Y,Z) the continuous solution, C
independent of N and of the trial class. The equality holds because the scheme makes the
other three terms of E_pi vanish. The remaining sentences are heuristic (not claims).

Ambiguities: (a) adaptedness of the random generator: (H.1) only asks measurability plus
phi(.,.,0,delta_0) in M^2; for Xhat to be adapted, b(t_i,...), sigma(t_i,...), f(t_i,...)
must be F_{t_i}-measurable -- the paper uses this tacitly (Cor 4.2's proof asserts the scheme
lies in S^0_N). A Lean clause adding "adapted coefficients" adds a hypothesis (narrower, if
reasonable). (b) M^pi is a martingale on the grid (discrete time).

Comparison (verdict recorded 2026-11-13T16:24:52Z):
Lean (rmk43_euler, "as printed"): for all n,m,d>0, T>0, the Brownian setting of Section 4
(F = augmented right-continuous filtration of F_0 and W, F_0 independent of W), xi_0, a
generator with (H.1) (constants G, alpha, beta_1, beta_2, L) and (H.2) (modulus rho), and
trial families Y_N, Z_N(i) of measurable functions of linear growth: there is C>0 such that
for all N>=1, every trial c in C_N and every solution u in S_N of (2.1) on pi_N driven by the
Brownian grid values,
  sup_{i<=N} (E|Xhat_i - X^pi_i|^2 + E|Yhat_i - Y^pi_i|^2)
    <= C (E|Yhat_0 - Y^pi_0|^2 + sum_{i<N} E|Zhat_i - Z^pi_i|^2 tau_N + E|M^pi_N|^2).
deepState implements (eq:deep_fbsde_exp) exactly (Xhat_0 = xi_0, Yhat_0 = y_0(xi_0),
Zhat_i = z_i(Xhat_i), true laws of Theta-hat_i, increments of the grid W).

Match: the first display of Remark 4.3 as I read it; the index ranges, tau_N weights and the
E|M^pi_N|^2 term match; ENNReal encoding of nonnegative quantities is harmless. C comes after
the data (paper prints no dependence for this C) and before N, c and u, so it is uniform in the
trial function (needed for the inf in the second display) and in N (stronger than needed).

Differences: (i) (H.2) and the linear-growth/measurability of the trial class are hypotheses;
the first display only uses (H.1)(2), but the remark sits under Corollary 4.2 whose hypotheses
these are and the remark's conclusion (second display) needs (H.2), so I read them as the
remark's context, not as an added restriction -- flagged. (ii) Only the first display: the
second display (the inf bound with omegabar, R_pi, Y_0, Zbar) is not stated in this unit, so
coverage is partial. (iii) No adaptedness hypothesis: the as-printed generator may be
non-adapted, as (H.1) prints it (the paper tacitly needs adaptedness; this clause is literal).
Verdict: faithful with representation choices, coverage partial.

Witness: —
Verdict: faithful with representation choices — Representation choices:
1. Hypotheses (H.2), measurability and linear growth of the trial functions: taken from the
   context of Corollary 4.2, on which Remark 4.3 comments and whose second display needs
   (H.2); harmless as a reading of the remark's setting, though the first display alone would
   need only (H.1)(2).
2. Trial class indexed by N with one C for all N >= 1: the paper's C = Y x prod Z_i depends on
   N; a C uniform in N is stronger than the printed bound needs.
3. Quantities in [0, infinity] (lintegral second moments, ofReal C): all are nonnegative.
4. Grid processes as Fin-indexed random variables; Brownian grid values as the driving W.

Coverage (recorded with the verdict): part of the claim, in one Lean statement
Disagreements with the author's review (shown 2026-11-13T16:25:03Z): No author review is recorded for this unit. Disagreement with audit/READINGS.md row 62: it
says the Euler bound of Remark 4.3 is read with "exists N_0, forall N >= N_0" (an under-claim);
the statement shown to me has "exists C > 0, forall N >= 1" with no threshold, i.e. the bound
for every grid as printed. The row should be brought in line with the statement (the statement
is the better reading). Agreement with row 62 that (H.2) and Corollary 4.2's trial-class
conditions are taken from context. The second display of Remark 4.3 is not in this unit.
