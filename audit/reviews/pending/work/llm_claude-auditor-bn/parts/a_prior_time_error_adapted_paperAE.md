# Lemma A.3 (line 5429)

**Hypotheses.** (H.1)-(H.2) in the Section 4 setting (the appendix proves Prop. 4.1, so the
Brownian filtration is in force; Itô isometry is used). alpha, beta_1, beta_2, G from
(H.1)(1), L from (H.1)(2). N in N *arbitrary* (no threshold). (X,Y,Z) the solution of (1.1) in
M^2; Zbar_i the conditional averages, Zbar its càdlàg piecewise-constant extension;
(X^pi, Y^pi, Z^pi, M^pi) in S_N *a* solution of (2.1) on pi_N. delta X = X - X^pi,
delta Y = Y - Y^pi, delta Z = Zbar - Z^pi, evaluated at grid times (delta X_i = X_{t_i} - X^pi_i).
(Adapted coefficients by convention.)

**Claim.** For all eps_1, eps_2 > 0 there is C (depending only on eps_1, eps_2 and the constants
of (H.1): T, L, G, alpha, beta_1, beta_2; whether the dimensions count among "the constants in
(H.1)" is left open by the text) such that for every N and every such solution:
  alpha E|G dX_N|^2 + sum_{i<N} E[ beta_2 |G dX_i|^2 + beta_1(|G* dY_i|^2 + |G* dZ_i|^2) ] tau_N
  <= sum_{i<N} E[ eps_1(|dY_i|^2 + |dZ_i|^2) + eps_2 |dX_i|^2 ] tau_N
     + C (omega_bar(tau_N)^2 + R_pi(X,Y,Z))
     + C tau_N^{1/2} ( sum_{i<N} E[|dX_i|^2 + |dY_i|^2 + |dZ_i|^2] tau_N + E|M^pi_N|^2 ).
Quantifier order: for all eps, exists C, for all N, for all solutions (C independent of N, of
the solution, of xi_0, of omega_bar). A version with C allowed to depend on the generator,
xi_0 or omega_bar but not on N is weaker than printed (partial). G* dZ_i is an n x d matrix,
norms Frobenius. dZ_i here is Zbar_i - Z^pi_i.
