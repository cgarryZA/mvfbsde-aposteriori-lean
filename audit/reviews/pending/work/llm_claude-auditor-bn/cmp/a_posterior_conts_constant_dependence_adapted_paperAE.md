# Remark 3.1 for Theorem 4.2 vs `a_posterior_conts_constant_dependence_adapted_paperAE`

Target inequalities: the three of the Theorem 4.2 statement (efficient with errCont, efficient
with errGrid, reliable with errGrid), for all approximations in S^0_N. Missing, as in the
Theorem 4.2 statement: (4.reliable_T) with the continuous error err, which is false as printed
(locked reading; the shift of Xh_N), so no constant, with any dependence, exists for it.
## The constant's dependence (all three constant-dependence statements)

Quantifier order: for all T > 0 and all reals alpha, beta_1, beta_2, L, kappa, kappa_1,
kappa_2, exists C > 0 such that for all n, m, d >= 1 and all G with specNorm G = kappa,
specNorm((G^T G)^{-1} G^T) = kappa_1 when n <= m, specNorm((G G^T)^{-1} G) = kappa_2 when
m <= n, and then all spaces, Brownian settings, xi_0, generators satisfying (H.1) with these
constants (and adaptedness, sigma's measurability), all moduli rho with (H.2), all solutions,
there is N_0 such that the target inequalities hold for N >= N_0.
So C is a function of exactly the quantities Remark 3.1 lists (T, alpha, beta_1, beta_2, L, the
spectral norm of G, of (G*G)^{-1}G* if m >= n, of (GG*)^{-1}G if n >= m), uniform in the
dimensions, the space, xi_0, the rest of the generator, the modulus and the solution. The
threshold N_0 depends on everything, which the remark leaves open (my reading). `specNorm` is
the operator norm R^l -> R^k with Euclidean norms: the spectral norm. The matrix inverses are
Lean's total inverses, but G has full rank by (H.1) (rank = min m n), so (G^T G) is invertible
when n <= m and (G G^T) when m <= n, the cases in which they are used. For m = n both conditions
apply, as printed ("if m >= n", "if n >= m"). Unused kappa's (e.g. kappa_1 when m < n) only let
C depend on an irrelevant parameter, which makes the statement no weaker for the cases used.

Verdict: the dependence is stated exactly as printed for the three true inequalities; the
statement is narrower by the conjunct that is false as printed (coverage partial).
