### RSZ:sec5.1:euler-milstein: MVFBSDE.PaperSpec.lq_euler_milstein
Pins: manuscript RSZ 2007.07731v3; project 1ab44cf27952e465062ed9c516e41279b1998fe1; hash ed839d34f480cba12842072accbd95ae (pl-fp-v1:e42ac4efe35bade24ffbc6f86d3fe60dc09901ea5a3dd70759d9b322868dcf04); source source=RSZ:sec5.1:euler-milstein@5bdcd4735eef02f7ba93900870fea864e1e765568bb4faca5204b5d29261d4f9
Reviewer: llm:claude-auditor-v (model, claude-auditor-v, self-declared); 2026-11-12T22:10:09Z; same model family as the author: unknown
Phase 1 specification (locked 2026-11-12T22:01:56Z):
# Reading: spec:MVFBSDE.PaperSpec.lq_euler_milstein (line 3489) -- my interpretation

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


The passage defines X^MS used in (5.5) and makes a small claim:
- Definition: on the uniform grid t_i = i tau_N, tau_N = T/N, X^MS is the explicit Euler scheme of
  (5.1a) with the drift -(1/c_a) Y_t replaced by -(1/c_a)(eta_t X_t + xi_t) (the decoupling field
  of (5.2)): X^MS_0 = x_0, X^MS_{i+1} = X^MS_i - (1/c_a)(eta_{t_i} X^MS_i + xi_{t_i}) tau_N + sigma DW_i,
  DW_i = W_{t_{i+1}} - W_{t_i} (the same Brownian increments as drive the numerical solution, so
  that E|X^MS_i - Xhat^P_i|^2 in (5.5) is meaningful).
- Claim: this Euler scheme coincides with the Milstein scheme here. Milstein adds
  (1/2) sigma sigma_x ((DW)^2 - tau); sigma is constant so sigma_x = 0 and the correction vanishes.
  So: the Milstein scheme for this SDE (drift a(t,x) = -(eta_t x + xi_t)/c_a, diffusion sigma) equals
  the Euler scheme, step by step.
- Edge cases: index range i = 0..N-1; eta, xi evaluated at the left endpoint t_i; X^MS deterministic
  start x_0. What "the Milstein scheme" means must be defined by the Lean (the paper does not define
  it); a faithful Lean statement shows the Milstein recursion with the sigma sigma' term equals the
  Euler recursion. A Lean that merely defines X^MS as the Euler recursion and proves nothing about
  Milstein covers only the definition part (partial).

Comparison (verdict recorded 2026-11-12T22:09:17Z):
# Comparison: spec:MVFBSDE.PaperSpec.lq_euler_milstein

Lean: ∀ cα s cx h cg T, ∀ m : ℝ → ℝ, ∀ t x τ dw, milsteinStep (lqDrift ...) (fun _ _ => s) t x τ dw
= eulerStep (lqDrift ...) (fun _ _ => s) t x τ dw, with eulerStep a b t x τ dw = x + a(t,x)τ + b(t,x)dw,
milsteinStep adds ½ b(t,x) ∂ₓb(t,x)(dw² - τ), lqDrift = -(1/cα)(lqEta t · x + lqXi m t).
Matches my reading: the Milstein scheme (with the standard σσ' correction, which the paper does
not define and the Lean defines in the usual way) coincides step by step with the Euler scheme
for this drift and the constant diffusion σ. It holds for every mean function m and every
parameter, which is broader than needed and harmless (the claim is algebraic: deriv of a constant
is 0). The definition part of the passage (X^MS as the Euler recursion with left-point η_{t_i},
ξ_{t_i}, start x_0, the grid's Brownian increments) is `lqXMS`, used in lq_true_error; I checked
it there and it matches.
Verdict: faithful, coverage full, basis direct.

Witness: —
Verdict: faithful
Coverage (recorded with the verdict): every clause, in one Lean statement
Disagreements with the author's review (shown 2026-11-12T22:09:28Z): none
