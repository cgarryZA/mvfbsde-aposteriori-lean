### RSZ:eq:TrueError, RSZ:eq:errorEstimate, RSZ:sec5.1:hybrid-scheme: MVFBSDE.hybridX
Pins: manuscript RSZ 2007.07731v3; project 1ab44cf27952e465062ed9c516e41279b1998fe1; hash 337da5a33c464f0ef5fc15e9768c7ce2 (pl-fp-v1:1321f7a0e8299de456927133599a9c37b76d0cc08f24ba630fae201412edc97f); source source=RSZ:sec5.1:hybrid-scheme@13d4ce8bf7005fefa068b225e63ea88831679df18098a20e23d0903e9954169d
Reviewer: llm:claude-auditor-t (model, claude-auditor-t, self-declared); 2026-11-12T22:07:02Z; same model family as the author: unknown
Phase 1 specification (locked 2026-11-12T22:03:00Z):
# Reading: def:MVFBSDE.hybridX (my interpretation)

Passages: hybrid-scheme outline (lines ~3341-3383), (5.3); also (5.5) and (5.6). Data: N, uniform
grid tau_N = T/N, a basis gamma = (gamma_1..gamma_K) of functions R -> R, weights
alpha^P_i in R^K for i = 0..N-1, the decoupling field yhat^P_i = (alpha^P_i)^* gamma, i.e.
x |-> sum_k alpha^P_{i,k} gamma_k(x). Then
  Xhat^P_0 = x_0,
  Xhat^P_{i+1} = Xhat^P_i - (1/c_alpha) yhat^P_i(Xhat^P_i) tau_N + sigma Delta W_i, i = 0..N-1,
with Delta W_i the Brownian increments of W (the true ones, not the regression samples).
Weights are deterministic. Note the drift uses the approximate field yhat (not Yhat at i+1).
Faithful: this recursion on indices 0..N for any weights/basis (the definition need not fix the
indicator basis or the Picard weights; those are separate). Defects: yhat_{i+1}, step other than
T/N, wrong sign, missing sigma.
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

Comparison (verdict recorded 2026-11-12T22:06:09Z):
# Comparison: def:MVFBSDE.hybridX

Verdict: faithful with representation choices.

Lean: hybridX cα s x0 T N yhat w: X_0 = x0, X_{i+1}(ω) = X_i(ω) - (1/cα)·yhat_i(X_i(ω))·(T/N) + s·(w_{i+1}(ω) - w_i(ω)), i < N. Matches (5.3): field ŷ_i at time i (not i+1), sign, step T/N, σ ΔW_i. Difference: yhat : Fin N → ℝ → ℝ is any function, not necessarily (α_i)^*γ. This is no extension: any function is a basis expansion with K = 1, γ_1 = that function, α = 1, and the paper allows an arbitrary set of basis functions; conversely weightField γ (α_i) instantiates yhat. The driver w is generic grid values (Brownian property left to the claims).

All from `review show` after the lock; my reading is my interpretation of the paper.

Witness: —
Verdict: faithful with representation choices — # Representation choices, and why each is harmless

- Decoupling functions given directly as functions ŷ_i rather than as weights and basis; equivalent (K = 1 shows every function is of the paper's form; weightField recovers the paper's parametrisation).
- Driver given as grid values w_i of a generic scalar process; the paper's is w_i = W_{t_i}.

Coverage (recorded with the verdict): every clause, in one Lean statement
Disagreements with the author's review (shown 2026-11-12T22:06:29Z): none
