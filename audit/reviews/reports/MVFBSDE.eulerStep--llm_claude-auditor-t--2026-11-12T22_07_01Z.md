### RSZ:eq:TrueError, RSZ:sec5.1:euler-milstein: MVFBSDE.eulerStep
Pins: manuscript RSZ 2007.07731v3; project 1ab44cf27952e465062ed9c516e41279b1998fe1; hash 5fe798d854021e11675c37c153d51cdb (pl-fp-v1:8f4c990d9d11dab01946ef1e93409a78c066034d6aa9b7eb79d6e1aeae724733); source —
Reviewer: llm:claude-auditor-t (model, claude-auditor-t, self-declared); 2026-11-12T22:07:01Z; same model family as the author: unknown
Phase 1 specification (locked 2026-11-12T22:03:00Z):
# Reading: def:MVFBSDE.eulerStep (my interpretation)

Passages: the X^MS sentence (explicit Euler scheme of (5.1a) with drift -(1/c_alpha)(eta_t x +
xi_t)) and (5.5). The paper prints no general Euler step; it uses the standard explicit Euler-
Maruyama step for dX = beta(t, X) dt + s(t, X) dW: x |-> x + beta(t_i, x) tau + s(t_i, x) Delta W_i,
coefficients evaluated at the left point (t_i, x). Faithful: exactly that (possibly specialised
to scalar or to constant diffusion). Defects: right-point evaluation, missing noise term, wrong
step.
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
# Comparison: def:MVFBSDE.eulerStep

Verdict: faithful.

Lean: eulerStep a b t x τ dw = x + a t x * τ + b t x * dw, the standard explicit Euler–Maruyama step with coefficients at the left point (t, x). Matches the scheme the paper names (it prints none in general). Scalar, as the example.

All from `review show` after the lock; my reading is my interpretation of the paper.

Witness: —
Verdict: faithful
Coverage (recorded with the verdict): every clause, in one Lean statement
Disagreements with the author's review (shown 2026-11-12T22:06:29Z): none
