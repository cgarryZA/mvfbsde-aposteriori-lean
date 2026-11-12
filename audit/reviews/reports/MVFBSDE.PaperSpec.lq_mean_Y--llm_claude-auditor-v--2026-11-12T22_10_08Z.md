### RSZ:sec5.1:mean-Y: MVFBSDE.PaperSpec.lq_mean_Y
Pins: manuscript RSZ 2007.07731v3; project 1ab44cf27952e465062ed9c516e41279b1998fe1; hash ed839d34f480cba14ba07abb95bcb683 (pl-fp-v1:a54f5203df80145a72afc79b31775c6b0721c3a93f967110846f4eb763db7c05); source source=RSZ:sec5.1:mean-Y@6962fbf6af760fe825cd4126f9a796743d86ebca992b35d43dd75b4da6af71a7
Reviewer: llm:claude-auditor-v (model, claude-auditor-v, self-declared); 2026-11-12T22:10:08Z; same model family as the author: unknown
Phase 1 specification (locked 2026-11-12T22:01:55Z):
# Reading: spec:MVFBSDE.PaperSpec.lq_mean_Y (line 3323) -- my interpretation

Common setting (my reading, Section 5.1, arXiv v3 lines 3265-3290). Equation (5.1) [subequations
(5.1a) forward, (5.1b) backward]: one-dimensional (n = m = d = 1) continuous-time MV-FBSDE driven
by a one-dimensional Brownian motion W on [0,T]:
  dX = -(1/c_a) Y dt + sigma dW, X_0 = x_0;  dY = -(c_x X + (hbar/c_a) E[Y_t]) dt + Z dW, Y_T = c_g X_T.
The paper states x_0, T, c_a, sigma, c_x, hbar > 0. It does NOT list c_g among the positive
constants (c_g is otherwise unrestricted in the printed text; the experiments use c_g = 0.3).
In the paper's generator notation (H.1 / eq. (1.1)): b(t,x,y,z,mu) = -y/c_a, sigma(...) = sigma
(constant), f(t,x,y,z,mu) = c_x x + (hbar/c_a) * (mean of the y-marginal of mu), g(x,nu) = c_g x,
xi_0 = x_0 (deterministic). The mean-field dependence is only through E[Y_t].
Equation numbers in Section 5 (counted in source order myself): (5.1) fbsde_lq, (5.2)
decouple_lq, (5.3) X^P, (5.4) X^{P-1}, (5.5) TrueError, (5.6) errorEstimate, (5.7) N,K,Lambda
choice, (5.8)-(5.12) Section 5.2.


Claim: for the solution of (5.1), for all t in [0,T]:
E[Y_t] = x_0 etabar_t exp(-(1/c_a) int_0^t etabar_u du), where, with e(t) = exp((d+ - d-)(T-t)),
etabar_t = (-C (e - 1) - c_g (d+ e - d-)) / ((d- e - d+) - c_g B (e - 1)),
B = 1/c_a, C = "C_x", d+- = -D +- sqrt(D^2 + B C), D = -hbar/(2 c_a).
- "C = C_x": C_x is not defined anywhere; I read it as a typo for c_x (the coefficient in (5.1b)).
  Under that reading I checked numerically that etabar solves the Riccati
  etabar' = etabar^2/c_a - (hbar/c_a) etabar - c_x with etabar_T = c_g, which is what E[Y] = etabar E[X]
  with dE[X] = -(1/c_a)E[Y]dt, dE[Y] = -(c_x E[X] + (hbar/c_a)E[Y])dt requires; and then
  E[X_t] = x_0 exp(-(1/c_a) int_0^t etabar). So the formula is right with C = c_x.
  A Lean statement using c_x for C is a representation choice (reading of an undefined symbol);
  this must be said.
- Denominator: d- < 0 < d+, so d- e - d+ < 0; with c_g >= 0 the whole denominator is < 0, never 0.
  With c_g < 0 it may vanish. Same remark on hypotheses as for (5.2).
- Hypotheses: the setting's positive parameters, a solution of (5.1). The claim does not need the
  decoupling ansatz of (5.2) (only the ODE system for the means, which follows by taking
  expectations, using integrability of the Ito integral).

Comparison (verdict recorded 2026-11-12T22:09:16Z):
# Comparison: spec:MVFBSDE.PaperSpec.lq_mean_Y

Lean: same setting and solution hypothesis as lq_decouple; ∀ t ∈ [0,T], E[Y_t] (Bochner integral)
= x0 · lqEtaBar(t) · exp(-(1/cα) ∫_0^t lqEtaBar(u) du), lqEtaBar with B = 1/cα, C = cx,
D = -h/(2cα), δ± = -D ± √(D² + BC), E = exp((δ⁺-δ⁻)(T-t)), and the printed fraction verbatim.
Matches my reading, including my reading of the undefined "C = C_x" as C = c_x (which I checked
makes η̄ solve the right Riccati equation with η̄_T = c_g). That is a reading of a typo, recorded as
a representation choice: harmless because C_x has no other meaning in the paper and c_x is the
only constant that makes the printed formula correct.
E[Y_t] as a Bochner integral: for a solution Y_t is integrable for every t (from the backward
equation), so no totalisation enters. Denominator: never zero for c_g ≥ 0; for negative c_g it may
vanish (same flag as lq_decouple; the Lean states the printed claim with c_g unrestricted).
Not proved yet.
Verdict: faithful with representation choices, coverage full, basis direct.

Witness: —
Verdict: faithful with representation choices — Representation choices: (1) the undefined symbol "C = C_x" read as C = c_x, the only reading that
makes the formula correct (I checked η̄ then solves η̄' = η̄²/c_α - (h̄/c_α)η̄ - c_x, η̄_T = c_g);
(2) E[Y_t] as a Bochner integral, which is the true mean since Y_t is integrable for a solution;
(3) per-t statement for t ∈ [0,T]. Flag: denominators may vanish for negative c_g, as printed.

Coverage (recorded with the verdict): every clause, in one Lean statement
Disagreements with the author's review (shown 2026-11-12T22:09:27Z): Minor, not a disagreement on the statement: the account says Y_s of an M² solution is square
integrable for a.e. s. For the per-t statement here, Y_t is integrable for every t ∈ [0,T]: the
backward equation gives Y_t a.s. equal to g(X_T) + ∫_t^T f ds - (stochastic integral), each term
integrable (X_T is a.s. equal to the forward expression, which is in L²). So the Bochner
integral E[Y_t] is the true mean at every t and no junk value enters.
