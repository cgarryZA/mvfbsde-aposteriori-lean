# Remark 3.1 for Corollary 4.3 vs `deep_bsde_constant_dependence_adapted_paperAE`

Target inequality: errCont(deep scheme output) <= C(rho^2 + R_pi + terminalLoss) for all trials
in the families at N (Corollary 4.3 comparison). Here C is chosen before the trial families
(after only the listed constants), so it is uniform over trial classes and their linear-growth
constants, as my reading expected.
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

Difference: the trial family Y may depend on N (as in the Corollary 4.3 statement), a
generalisation; constant families give the printed claim (broader).
