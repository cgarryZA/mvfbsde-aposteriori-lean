# Comparison: wp_bwd_imp_adapted vs Theorem 2.5 (arXiv v3; journal 2.8)

## The statement
For n, m, d > 0, T > 0, any space and filtration, xi_0 and adapted generator with (H.1): there is
N_0 >= 1 such that for every N >= N_0 and every driving martingale W of pi_N, (2.1) has a
solution in S_N (`IsSolution` = `InSN` and `SolvesScheme`) and any two solutions agree a.s. at
every grid index (Z at i < N).

## Item by item
- (2.1) `SolvesScheme`: as printed (drift, diffusion, driver at (t_i, Theta_i, Law Theta_i),
  X_0 = xi_0, Y_N = g(X_N, Law X_N)). Matches.
- "For all sufficiently large N": exists N_0 after the generator and xi_0. Matches. W after N_0:
  uniform in W (more than printed, and for the existence part a genuinely stronger claim).
- Unique solution: existence and a.s. equality at grid indices (no Z_N in the Lean, the intended
  reading). Matches in shape.
- Solution space (S): existence in the grid space is weaker than existence in the literal S_N;
  uniqueness in the grid space is stronger. Neither implies the other. And the literal printed
  claim is false for filtrations carrying information strictly between grid times (common note:
  W Brownian, zeta revealed at an irrational time), so the Lean is the discrete-time reading
  under which the theorem holds, not the printed definition.
- Vacuity: hypotheses hold together (linear example); the conclusion is an existence claim, so
  not vacuous.

## Verdict
Mismatched: the Lean states existence and uniqueness in the grid solution space, uniformly over
the grid's driving martingales; the printed theorem, read with Definition 2.1 as printed, is a
different claim (and false in general). The Lean is the evident intended corrected reading; it
should be declared as a correction.
