### RSZ:sec5.1:euler-milstein: MVFBSDE.milsteinStep
Pins: manuscript RSZ 2007.07731v3; project 1ab44cf27952e465062ed9c516e41279b1998fe1; hash 5fe798d854021e11ab7f181acb77da66 (pl-fp-v1:df794b662d40636c022dc475130434d314351bf770ac13b8f5ddb389804d5e25); source —
Reviewer: llm:claude-auditor-t (model, claude-auditor-t, self-declared); 2026-11-12T22:07:02Z; same model family as the author: unknown
Phase 1 specification (locked 2026-11-12T22:03:00Z):
# Reading: def:MVFBSDE.milsteinStep (my interpretation)

Passage: "(which coincides with the Milstein scheme here)", line ~3491. The paper prints no
Milstein scheme. The standard scalar Milstein step for dX = beta(t,X) dt + s(t,X) dW is
x |-> x + beta(t_i,x) tau + s(t_i,x) Delta W + (1/2) s(t_i,x) d_x s(t_i,x) ((Delta W)^2 - tau).
In the example s = sigma is constant, so the correction vanishes and Milstein = Euler: that is
the printed remark. Faithful: the standard Milstein step (scalar), or a form that names the
correction term through the derivative of the diffusion in x. A definition that hard-codes the
correction as 0, or omits it, would make the "coincides" claim trivially true by definition:
that would be a defect (mismatched), since "Milstein" in the paper means the standard scheme.
Other defects: factor 1/2 missing, (Delta W)^2 without - tau.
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
# Comparison: def:MVFBSDE.milsteinStep

Verdict: faithful with representation choices.

Lean: milsteinStep a b t x τ dw = x + a t x τ + b t x dw + (1/2) b t x · deriv (b t) x · (dw² - τ). This is the standard scalar Milstein step, with the correction term written through the x-derivative of the diffusion, not hard-coded; so 'Euler coincides with Milstein here' is a genuine statement (true because the diffusion σ is constant, deriv = 0). The paper prints no Milstein scheme; I judged against the standard one.

All from `review show` after the lock; my reading is my interpretation of the paper.

Witness: —
Verdict: faithful with representation choices — # Representation choices, and why each is harmless

- deriv is Lean's totalised derivative (0 where b(t,·) is not differentiable); the Milstein scheme is only defined for differentiable diffusions, and the paper's diffusion is constant, where deriv = 0 is the true derivative.

Coverage (recorded with the verdict): every clause, in one Lean statement
Disagreements with the author's review (shown 2026-11-12T22:06:29Z): none
