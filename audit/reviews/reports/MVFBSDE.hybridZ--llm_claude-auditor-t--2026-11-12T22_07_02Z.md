### RSZ:eq:TrueError, RSZ:eq:errorEstimate, RSZ:sec5.1:hybrid-scheme: MVFBSDE.hybridZ
Pins: manuscript RSZ 2007.07731v3; project 1ab44cf27952e465062ed9c516e41279b1998fe1; hash dc0bc46507a1a708f06d4cb49544f126 (pl-fp-v1:be35dd62121fad9bf1c3bc77b940599b61dac4f1193df31ae0272a621e4c5c24); source source=RSZ:sec5.1:hybrid-scheme@13d4ce8bf7005fefa068b225e63ea88831679df18098a20e23d0903e9954169d
Reviewer: llm:claude-auditor-t (model, claude-auditor-t, self-declared); 2026-11-12T22:07:02Z; same model family as the author: unknown
Phase 1 specification (locked 2026-11-12T22:03:00Z):
# Reading: def:MVFBSDE.hybridZ (my interpretation)

Passage: hybrid-scheme outline: Zhat^P_i = zhat^P_i(Xhat^P_i) = (beta^P_i)^* gamma (Xhat^P_i),
i = 0..N-1. Zhat_N is not defined by the paper and never used ((5.5) sums Z over i <= N-1, (5.6)
over j <= i <= N-1). A Lean value at i = N (e.g. 0, or the formula extended with some beta_N) is
a harmless totalisation provided no use reads it. Defects: evaluation at the wrong point, using
alpha instead of beta, wrong index.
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
# Comparison: def:MVFBSDE.hybridZ

Verdict: faithful with representation choices.

Lean: hybridZ ... (i : Fin N) ω = zhat i (hybridX ... i.castSucc ω): Ẑ_i = ẑ_i(X̂_i) for i < N only; Ẑ_N is not defined, as in the paper (my reading allowed a totalisation; there is none). Note: zhat and yhat are independent arguments; X̂ is driven by yhat, as in the paper.

All from `review show` after the lock; my reading is my interpretation of the paper.

Witness: —
Verdict: faithful with representation choices — # Representation choices, and why each is harmless

- ẑ_i as arbitrary functions (equivalent to (β_i)^*γ with K = 1); driver as generic grid values.

Coverage (recorded with the verdict): every clause, in one Lean statement
Disagreements with the author's review (shown 2026-11-12T22:06:30Z): none
