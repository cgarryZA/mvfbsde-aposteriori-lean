### RSZ:eq:TrueError, RSZ:eq:errorEstimate, RSZ:sec5.1:hybrid-scheme: MVFBSDE.hybridY
Pins: manuscript RSZ 2007.07731v3; project 1ab44cf27952e465062ed9c516e41279b1998fe1; hash bf75c90090be4c378a8e787f463b3233 (pl-fp-v1:a7a9223717340ad3da12fa06e4de5336982ad422438dc97aee0bf2f3d6723978); source source=RSZ:sec5.1:hybrid-scheme@13d4ce8bf7005fefa068b225e63ea88831679df18098a20e23d0903e9954169d
Reviewer: llm:claude-auditor-t (model, claude-auditor-t, self-declared); 2026-11-12T22:07:02Z; same model family as the author: unknown
Phase 1 specification (locked 2026-11-12T22:03:00Z):
# Reading: def:MVFBSDE.hybridY (my interpretation)

Passage: hybrid-scheme outline, after (5.3): Yhat^P_N = c_g Xhat^P_N and Yhat^P_i =
yhat^P_i(Xhat^P_i) = (alpha^P_i)^* gamma (Xhat^P_i) for i = 0..N-1, with Xhat^P from (5.3).
Edge case: at i = N the value is c_g Xhat_N, NOT the basis expansion (there is no alpha_N). Used
in (5.5) (max over 0 <= i <= N, so Y_N enters) and (5.6) (Yhat_{i+1} up to i+1 = N, and Yhat_0).
Defects: Y_N given by a basis field, Y_i evaluated at Xhat_{i+1}, indices off by one.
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
# Comparison: def:MVFBSDE.hybridY

Verdict: faithful with representation choices.

Lean: hybridY = Fin.lastCases (c_g · hybridX(...)(last N)) (fun i => yhat i (hybridX ... i.castSucc)). So Ŷ_N = c_g X̂_N and Ŷ_i = ŷ_i(X̂_i), i < N. Matches the printed definition, including the edge case at i = N. Same representation of ŷ and of the driver as hybridX.

All from `review show` after the lock; my reading is my interpretation of the paper.

Witness: —
Verdict: faithful with representation choices — # Representation choices, and why each is harmless

- ŷ_i as arbitrary functions (equivalent to the basis form, see hybridX); driver as generic grid values.

Coverage (recorded with the verdict): every clause, in one Lean statement
Disagreements with the author's review (shown 2026-11-12T22:06:30Z): none
