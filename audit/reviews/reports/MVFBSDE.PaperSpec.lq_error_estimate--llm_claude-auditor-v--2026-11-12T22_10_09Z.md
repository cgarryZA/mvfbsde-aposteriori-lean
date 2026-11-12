### RSZ:eq:errorEstimate: MVFBSDE.PaperSpec.lq_error_estimate
Pins: manuscript RSZ 2007.07731v3; project 1ab44cf27952e465062ed9c516e41279b1998fe1; hash ed839d34f480cba1fddc9dcba7bfb413 (pl-fp-v1:8bd37c44b7746e95dee36653abbbeb7ff5ffb9026a68f38b7d0ddf99661bccef); source source=RSZ:eq:errorEstimate@d090ba100eaac0f2194c972f6ddff11b05311fd13054cde6067599228b082bbe
Reviewer: llm:claude-auditor-v (model, claude-auditor-v, self-declared); 2026-11-12T22:10:09Z; same model family as the author: unknown
Phase 1 specification (locked 2026-11-12T22:01:56Z):
# Reading: spec:MVFBSDE.PaperSpec.lq_error_estimate (line 3493, eq. (5.6)) -- my interpretation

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


Claim (5.6): for a numerical solution (Xhat, Yhat, Zhat) produced by the hybrid scheme on pi_N
(uniform, tau_N = T/N), i.e. Xhat_0 = x_0, Xhat_{i+1} = Xhat_i - (1/c_a) yhat_i(Xhat_i) tau_N + sigma DW_i
(5.3), Yhat_N = c_g Xhat_N, Yhat_i = yhat_i(Xhat_i), Zhat_i = zhat_i(Xhat_i) for i < N, the a
posteriori estimator (1.3) [eq:error_estimator_intro: E|Xhat_0 - xi_0|^2 + E|Yhat_T - g(Xhat_T, law)|^2
+ max_i E|forward residual|^2 + max_i E|backward residual|^2] applied to the generator of (5.1)
equals
  max_{0<=i<=N-1} E| Yhat_{i+1} - Yhat_0 + sum_{j=0}^{i} ((c_x Xhat_j + (hbar/c_a) E[Yhat_j]) tau_N - Zhat_j DW_j) |^2.
Why (my check): first term 0 (Xhat_0 = x_0 = xi_0); second 0 (Yhat_N = c_g Xhat_N = g); the forward
residual Xhat_{i+1} - Xhat_0 - sum_j(-(1/c_a)Yhat_j tau_N + sigma DW_j) = 0 by telescoping (5.3) with
Yhat_j = yhat_j(Xhat_j); what remains is the backward term with f = c_x x + (hbar/c_a)E[y].
- It is an identity for every choice of the decoupling-field functions yhat_i, zhat_i (the weights,
  basis, regression and Picard step are irrelevant), given enough integrability for the
  expectations to be finite (the indicator basis gives bounded piecewise constant yhat, zhat; in
  Lean, totalised expectations of non-integrable functions would be 0 -- check that it does not
  matter, it holds on both sides identically).
- DW_i: Brownian increments (the estimator allows a general discrete martingale; here the scheme's
  increments). The identity does not depend on the law of DW.
- E[Yhat_j] is the true mean (not the empirical one) in (5.6); the estimator's measure argument
  is the law of Yhat_j.
- Hypotheses: parameters of the setting; nothing about (H.1) needed.
A faithful Lean statement: for all yhat, zhat (perhaps measurable/bounded), with Xhat defined by
(5.3), the paper's general estimator specialised to this generator equals the displayed max.
A Lean that only defines the right-hand side as "the estimator" without the equation to the
general estimator would cover the claim only partly.

Comparison (verdict recorded 2026-11-12T22:09:17Z):
# Comparison: spec:MVFBSDE.PaperSpec.lq_error_estimate (5.6)

Lean: for the setting's positive parameters (c_g unrestricted), all N ≥ 1, K ≥ 3, x_min, x_max and
all weight vectors a, b : Fin N → ℝ^K, every probability space with a Brownian setting: with
w_i = W_{t_i}, ŷ_i = a_iᵀγ, ẑ_i = b_iᵀγ for the indicator basis γ, X̂ = hybridX (5.3: X̂_0 = x_0,
X̂_{i+1} = X̂_i - (1/cα) ŷ_i(X̂_i) τ_N + s ΔW_i), Ŷ = hybridY (Ŷ_N = c_g X̂_N, Ŷ_i = ŷ_i(X̂_i)),
Ẑ_i = ẑ_i(X̂_i):
introEstimator (the estimator (1.2): E|X̂_0-ξ₀|² + E|Ŷ_N - g|² + max forward residual + max
backward residual, with b, σ, f of lqGenerator, Δ_j = t_{j+1}-t_j and ΔW_j)
= max_{i<N} E|Ŷ_{i+1} - Ŷ_0 + Σ_{j≤i} ((c_x X̂_j + (h/cα) E[Ŷ_j]) τ_N - Ẑ_j ΔW_j)|².
Matches my reading term by term: index ranges (i = 0..N-1, j = 0..i via Finset.Iic), the true
mean E[Ŷ_j] (not the empirical one), uniform grid τ_N = T/N, ξ₀ = x_0. The weights are arbitrary,
which contains every output of the hybrid scheme (whatever the Picard/regression steps produce),
as the identity requires. The indicator basis and K ≥ 3 are the paper's. Expectations are
lintegrals of ‖·‖² in [0,∞] (no totalisation issue; E[Ŷ_j] is a Bochner integral of a bounded
function, so it is the true mean). Lean checks that the estimator's (1.2) encoding uses the law
of Θ̂_j, so its f-term is c_x X̂_j + (h/cα) E[Ŷ_j] as in (5.6).
Verdict: faithful, coverage full, basis direct.

Witness: —
Verdict: faithful
Coverage (recorded with the verdict): every clause, in one Lean statement
Disagreements with the author's review (shown 2026-11-12T22:09:29Z): none
