## Lemma A.3 (arXiv v3 and journal), l.5429-5489 (my reading)

Setting S0; (H.1), (H.2); alpha, beta_1, beta_2, G from (H.1)(1), L from (H.1)(2); N in naturals
(any N, not only large: but a discrete solution must be given); (X,Y,Z) in M^2 the solution of
(1.1); Z_bar_i as in Prop 4.1, Z_bar its càdlàg (piecewise constant) extension on pi_N;
(X^pi,Y^pi,Z^pi,M^pi) in S_N a solution of (2.1) on pi_N ("a solution": no uniqueness used);
delta X = X - X^pi, delta Y = Y - Y^pi, delta Z = Z_bar - Z^pi at grid points.
Claim: for all eps_1, eps_2 > 0,
  alpha E|G dX_N|^2 + sum_{i<N} E[beta_2 |G dX_i|^2 + beta_1 (|G^* dY_i|^2 + |G^* dZ_i|^2)] tau_N
  <= sum_{i<N} E[eps_1(|dY_i|^2 + |dZ_i|^2) + eps_2 |dX_i|^2] tau_N
     + C (omega_bar(tau_N)^2 + R_pi(X,Y,Z))
     + C tau_N^{1/2} ( sum_{i<N} E[|dX_i|^2 + |dY_i|^2 + |dZ_i|^2] tau_N + E|M^pi_N|^2 ),
with C depending only on eps_1, eps_2 and the constants of (H.1).
Quantifiers: forall eps_1, eps_2 > 0, exists C = C(eps_1, eps_2, constants of (H.1)) such that
for all N and all data/solutions as above the inequality holds. C does not depend on N, on the
discrete solution, on omega_bar, on xi_0 or the size of the integrability data of (H.1)(3) (they
are not "constants"). The "constants in (H.1)" are T, alpha, beta_1, beta_2, L, G (and possibly
n, m, d, which (H.1) also fixes). A statement with C allowed to depend on the instance (generator,
solution, omega_bar) but not on N is weaker than printed; I would call it narrower in its
constant-dependence part (under-claim), and note it.
