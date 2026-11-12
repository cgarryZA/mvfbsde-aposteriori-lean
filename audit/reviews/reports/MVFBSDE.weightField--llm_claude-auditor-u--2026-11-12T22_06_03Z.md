### RSZ:eq:TrueError, RSZ:eq:errorEstimate, RSZ:sec5.1:hybrid-scheme, RSZ:sec5.1:picard-lsmc: MVFBSDE.weightField
Pins: manuscript RSZ 2007.07731v3; project 1ab44cf27952e465062ed9c516e41279b1998fe1; hash 77634b1da22504767537f54dc0a0d809 (pl-fp-v1:c7c80a811b2dedccfec0416a16c6132c4a871c50e08a1a6ff95c040ce92e6045); source source=RSZ:sec5.1:hybrid-scheme@13d4ce8bf7005fefa068b225e63ea88831679df18098a20e23d0903e9954169d
Reviewer: llm:claude-auditor-u (model, claude-auditor-u, self-declared); 2026-11-12T22:06:03Z; same model family as the author: unknown
Phase 1 specification (locked 2026-11-12T22:01:26Z):
# Reading (my interpretation): weightField

l.3360-3366 and l.3400-3449: the approximate decoupling fields y_i = (alpha_i)^* gamma : R -> R,
z_i = (beta_i)^* gamma, i = 0..N-1, with weights alpha_i, beta_i in R^K: y(x) = sum_k alpha_k
gamma_k(x), the Euclidean inner product of the weight vector with the basis vector at x. A
weightField is presumably this map (weights, basis) -> field. Used in (5.3), (5.4), the argmin
regressions and the estimator (5.6)/(5.5) through Y^P_i = y_i(X^P_i), Z^P_i = z_i(X^P_i).
Expected: x |-> sum_{k=1}^K w_k gamma_k(x); for a family over i, per-time weights. No
conventions beyond the transpose (real, so ^* is plain transpose).

Comparison (verdict recorded 2026-11-12T22:04:19Z):
Lean: `weightField γ a x = ∑_{k : Fin K} a_k γ_k(x)`: (a)^* γ evaluated at x, real weights,
for any family of basis functions. Matches l.3362 (y = α^* γ, z = β^* γ). Nothing differs.

Witness: —
Verdict: faithful
Coverage (recorded with the verdict): every clause, in one Lean statement
Disagreements with the author's review (shown 2026-11-12T22:04:32Z): none
