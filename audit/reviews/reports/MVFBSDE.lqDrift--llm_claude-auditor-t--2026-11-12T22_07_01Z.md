### RSZ:eq:TrueError, RSZ:sec5.1:euler-milstein: MVFBSDE.lqDrift
Pins: manuscript RSZ 2007.07731v3; project 1ab44cf27952e465062ed9c516e41279b1998fe1; hash b6172bff77b4742a705fbae71867dfc2 (pl-fp-v1:471c7e5d69a713f4a3a80308a7074e411bc3797e8c7667c66d8de0e23ad14758); source —
Reviewer: llm:claude-auditor-t (model, claude-auditor-t, self-declared); 2026-11-12T22:07:01Z; same model family as the author: unknown
Phase 1 specification (locked 2026-11-12T22:03:18Z):
# Reading: def:MVFBSDE.lqDrift (my interpretation)

Passage: below (5.5), lines ~3489-3492: the drift used for X^MS is the forward drift of (5.1a),
-(1/c_alpha) Y_t, with Y_t replaced by its decoupling field eta_t X_t + xi_t:
  beta(t, x) = -(1/c_alpha) (eta_t x + xi_t),  t in [0,T], x in R,
with eta, xi from (5.2). Parameters: c_alpha and the two deterministic functions (or the
parameters that determine them: c_x, c_g, hbar, T, x_0 through E[Y]). A deterministic function
of (t, x), affine in x. Defects: missing xi or eta, sign, c_alpha multiplying instead of
dividing, using etabar instead of eta.
Setting (my reading of Section 5.1 of arXiv v3, lines 3265-3530). Equation numbers, checked
against the source (\numberwithin{equation}{section}; a subequations block is one number):
(5.1) = eq:fbsde_lq (5.1a fwd, 5.1b bwd), (5.2) = eq:decouple_lq, (5.3) = eq:X^P,
(5.4) = eq:X^P-1, (5.5) = eq:TrueError, (5.6) = eq:errorEstimate, (5.7) = eq:NKLambda.
The example is scalar: n = m = d = 1. Parameters x_0, T, c_alpha, sigma, c_x, hbar are stated
positive (line ~3283); c_g is NOT in that list (it appears only in Y_T = c_g X_T and later is set
to 0.3). Grid: uniform pi_N, tau_N = T/N, t_i = i tau_N, Delta W_i = W_{t_{i+1}} - W_{t_i}.
In the paper's general frame (Section 2, (2.1)/(H.1)) the generator is (b, sigma, f, g) with
b, sigma, f : Omega x [0,T] x R^n x R^m x R^{m x d} x P_2(R^{n+m+md}) -> ..., g : Omega x R^n x
P_2(R^n) -> R^m, and the backward equation is Delta Y = -f tau + Z Delta W + Delta M. This is my
interpretation, not the paper's words.

Comparison (verdict recorded 2026-11-12T22:06:07Z):
# Comparison: def:MVFBSDE.lqDrift

Verdict: faithful with representation choices.

Lean: lqDrift cα cx h cg T m t x = -(1/cα)(lqEta ... t * x + lqXi ... m t). Matches the drift -(1/c_α)(η_t x + ξ_t) of the X^MS sentence: η and ξ (not η̄), sign and division correct. The mean E[Y_s] entering ξ is a parameter m, the reading (a) of my lqXi reading.

All from `review show` after the lock; my reading is my interpretation of the paper.

Witness: —
Verdict: faithful with representation choices — # Representation choices, and why each is harmless

- The mean s |-> E[Y_s] in ξ is an explicit argument m; the paper's drift is recovered with m = the solution's mean (or the explicit formula of the mean-Y sentence). The definition adds no constraint and drops none.

Coverage (recorded with the verdict): every clause, in one Lean statement
Disagreements with the author's review (shown 2026-11-12T22:06:27Z): none
