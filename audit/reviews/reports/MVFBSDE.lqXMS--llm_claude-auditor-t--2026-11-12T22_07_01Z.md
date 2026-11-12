### RSZ:eq:TrueError: MVFBSDE.lqXMS
Pins: manuscript RSZ 2007.07731v3; project 1ab44cf27952e465062ed9c516e41279b1998fe1; hash b85acdef91161995d7f25cc695c0114d (pl-fp-v1:4a660371ec78513c77446713c0f3c17bd91c99599a3bd0465da8563a932d4ab6); source —
Reviewer: llm:claude-auditor-t (model, claude-auditor-t, self-declared); 2026-11-12T22:07:01Z; same model family as the author: unknown
Phase 1 specification (locked 2026-11-12T22:02:59Z):
# Reading: def:MVFBSDE.lqXMS (my interpretation)

Passage: below (5.5), lines ~3489-3492: X^MS is the explicit Euler scheme of (5.1a) with the
drift -(1/c_alpha) Y_t replaced by -(1/c_alpha)(eta_t X_t + xi_t). On the uniform grid pi_N:
  X^MS_0 = x_0,
  X^MS_{i+1} = X^MS_i - (1/c_alpha)(eta_{t_i} X^MS_i + xi_{t_i}) tau_N + sigma Delta W_i,
  i = 0, ..., N-1,
a random variable for each i (a function of omega through Delta W_i), driven by the same
Brownian increments as the numerical solution (the paper simulates both "simultaneously" with
the same paths, line ~3532; for (5.5) as an identity of expectations, the coupling with the same
W matters because the cross term E|X^MS_i - Xhat_i|^2 depends on the joint law). Parameters:
x_0, c_alpha, sigma, eta, xi (from (5.2)), N, T, the increments. Drift evaluated at the left
point t_i (explicit). Index range 0..N. Defects: evaluation at t_{i+1}, missing xi, different
increments, step size other than T/N.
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
# Comparison: def:MVFBSDE.lqXMS

Verdict: faithful with representation choices.

Lean: lqXMS ... m N w : Fin (N+1) → Ω → ℝ by Fin.induction, X_0 = x0, X_{i+1}(ω) = eulerStep (lqDrift ... m) (fun _ _ => s) (gridTime T N i) (X_i ω) (stepSize T N) (w_{i+1} ω - w_i ω) = X_i - (1/c_α)(η_{t_i}X_i + ξ_{t_i})τ_N + σ ΔW_i, with t_i = i·T/N, τ_N = T/N. Matches my reading: explicit (left-point) Euler, drift with η and ξ, uniform grid, indices 0..N. The driver is the grid values w_i of a scalar process; that w is a Brownian motion, and that it is the same w as for X̂^P, is to be imposed by the claims that use lqXMS (the definition is parametric in it).

All from `review show` after the lock; my reading is my interpretation of the paper.

Witness: —
Verdict: faithful with representation choices — # Representation choices, and why each is harmless

- The driver is a generic family of grid values w : Fin (N+1) → Ω → ℝ with ΔW_i = w_{i+1} - w_i; the paper's X^MS is the instance w_i = W_{t_i}.
- E[Y] enters through the parameter m of lqXi (see lqXi).
- Grid indices as Fin (N+1) via Fin.induction; same index range 0..N.

Coverage (recorded with the verdict): every clause, in one Lean statement
Disagreements with the author's review (shown 2026-11-12T22:06:28Z): none
