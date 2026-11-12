### RSZ:eq:TrueError, RSZ:eq:decouple_lq, RSZ:sec5.1:euler-milstein: MVFBSDE.lqXi
Pins: manuscript RSZ 2007.07731v3; project 1ab44cf27952e465062ed9c516e41279b1998fe1; hash c833ecca44ca98874bee4deef99125c3 (pl-fp-v1:78c7790b566825c27a5073dccc6658fceb7ec3c838851cd2ff0108581ffa615c); source —
Reviewer: llm:claude-auditor-t (model, claude-auditor-t, self-declared); 2026-11-12T22:07:01Z; same model family as the author: unknown
Phase 1 specification (locked 2026-11-12T22:02:59Z):
# Reading: def:MVFBSDE.lqXi (my interpretation)

Passage: (5.2), second line: for t in [0,T],
  xi_t = (hbar/c_alpha) * int_t^T E[Y_s] * exp( -(1/c_alpha) int_t^s eta_u du ) ds,
with eta as in (5.2) line 1. What E[Y_s] is: in (5.2) it is the mean of the solution's Y at time
s; the next sentence (mean-Y claim) gives the explicit expression
  E[Y_s] = x_0 etabar_s exp( -(1/c_alpha) int_0^s etabar_u du ).
Readings admitted: (a) xi takes the mean function s |-> E[Y_s] as an input (a parameter m(s)),
(b) xi is defined with the explicit expression from the mean-Y sentence. Both say what the paper
prints when combined with the mean-Y claim; (b) builds that claim into the definition, so (b) is
a representation choice that relies on the separate mean-Y claim and must be named.
Integrals: Lebesgue/interval integrals over [t,T] and [t,s], t <= s <= T; the integrands are
continuous so Lean's totalisation is harmless. Orientation: int_t^T (not int_0^t), inner
exponent -(1/c_alpha) int_t^s eta (sign minus; eta, not etabar). Terminal value xi_T = 0.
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

Comparison (verdict recorded 2026-11-12T22:06:08Z):
# Comparison: def:MVFBSDE.lqXi

Verdict: faithful with representation choices.

Lean: lqXi cα cx h cg T m t = h/cα · ∫_{t..T} m(s)·exp(-(1/cα)·∫_{t..s} lqEta u du) ds. Matches (5.2), second line: factor h̄/c_α, outer integral from t to T, inner exponent -(1/c_α)∫_t^s η (η, not η̄). Differences: E[Y_s] is the parameter m (my reading (a)); interval integrals are oriented and totalised (0 if not integrable). For t ≤ T and continuous m (the case of the paper, since E[Y] is continuous) these are the Riemann/Lebesgue integrals of the paper.

All from `review show` after the lock; my reading is my interpretation of the paper.

Witness: —
Verdict: faithful with representation choices — # Representation choices, and why each is harmless

- E[Y_s] is an explicit argument m rather than the mean of a solution or the explicit formula of the mean-Y sentence; instantiating m recovers the printed ξ. Linking m to the solution is the business of the claims that use lqXi.
- Interval integrals: totalised (0) for non-integrable m, which does not occur for the continuous mean the paper has in mind; for t > T orientation differs, outside the paper's domain t ∈ [0,T].

Coverage (recorded with the verdict): every clause, in one Lean statement
Disagreements with the author's review (shown 2026-11-12T22:06:28Z): none
