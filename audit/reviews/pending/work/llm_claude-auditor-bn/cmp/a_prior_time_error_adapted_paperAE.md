# Lemma A.3 vs `a_prior_time_error_adapted_paperAE`

Quantifiers: for all n, m >= 1, T > 0, G, alpha, beta_1, beta_2, L, eps_1 > 0, eps_2 > 0,
exists C > 0 such that for all d >= 1, all spaces, settings, xi_0, generators with (H.1) for
these constants (and adaptedness, sigma's measurability), all rho with (H.2), all N >= 1, all
solutions (X,Y,Z) and all grid solutions u of (2.1): the inequality.
So C depends only on eps_1, eps_2 and the constants of (H.1) (T, G, alpha, beta_1, beta_2, L,
and n, m through the type of G), not on N, the solution, xi_0, the modulus or d. Printed:
"depending only on eps_1, eps_2 and the constants in (H.1)". The Lean is uniform in d as well;
whether d counts among "the constants in (H.1)" the text leaves open (my reading), so this is at
least the printed dependence. N is arbitrary (no threshold), as printed.
Inequality (`AprioriTimeErrorBound`): dX_i = X_{t_i} - X^pi_i, dY_i = Y_{t_i} - Y^pi_i,
dZ_i = Zbar_i - Z^pi_i; left side alpha E|G dX_N|^2 + sum_{i<N} E[beta_2|G dX_i|^2 +
beta_1(|G^T dY_i|^2 + |G^T dZ_i|^2)] tau; right side sum E[eps_1(|dY_i|^2 + |dZ_i|^2) +
eps_2|dX_i|^2] tau + C(rho(tau)^2 + R_pi) + C sqrt(tau)(sum E[|dX_i|^2 + |dY_i|^2 + |dZ_i|^2] tau
+ E|M^pi_N|^2). Term by term the printed inequality; G^T dZ_i is `leftMul G^T` (n x d), norms
Frobenius. ofReal of alpha, beta's, eps's: nonnegative under (H.1) and the eps hypotheses.
Differences: u ranges over grid solutions (contains the paper's "a solution in S_N"), and C is
uniform in d: both make the statement broader.
