# Reading: "uniquely solvable for all sources" in Proposition 2.4's hypothesis (my interpretation)

Context. Prop 2.4, under (H.1), with beta_1, beta_2, G from (H.1)(1), N_0 from Prop 2.1, a fixed
N >= N_0, assumes: there is lambda_0 in [0, 1) such that for EVERY (phi, psi, gamma) in
M^2(0,T; R^n x R^{n x d} x R^m) and every eta in L^2(F_T; R^m), the lambda-system (2.3) with
lambda = lambda_0 and sources (phi, psi, gamma, eta) admits a unique solution in S_N.

The predicate, at fixed data (generator (b, sigma, f, g), G, beta_1, beta_2, xi_0, W, filtration,
N, lambda): for all sources (phi, psi, gamma, eta) as above, (2.3) has a solution in S_N, and any
two solutions in S_N coincide.

- Which space: S_N of Definition 2.1 AS PRINTED ("literal"): 4-tuples (X, Y, Z, M) in M^2 (adapted,
  square integrable), piecewise constant on [t_i, t_{i+1}) for i < N, with M_0 = 0, M a martingale
  on [0, T] strongly orthogonal to W (M W^* a martingale on [0, T]) - the martingale conditions
  asked in continuous time on all of [0, T], not only along the grid.
- Solves (2.3): for every i in {0..N-1}: Delta X_i = [ (1-l) beta_1 (-G^* Y_i) + l b(t_i, Th_i,
  Law Th_i) + phi_i ] tau_N + [ (1-l) beta_1 (-G^* Z_i) + l sigma(...) + psi_i ] Delta W_i;
  Delta Y_i = -[ (1-l) beta_2 G X_i + l f(...) + gamma_i ] tau_N + Z_i Delta W_i + Delta M_i;
  X_0 = xi_0; Y_N = (1-l) G X_N + l g(X_N, Law X_N) + eta; equalities P-a.s. (notation).
  Sources enter only at grid times (phi_i = phi_{t_i}).
- Which sources: all of M^2 (adapted, square integrable) for (phi, psi, gamma), all of
  L^2(F_T) for eta. xi_0 is NOT quantified: it is the fixed initial condition of (H.1)(3).
  Generator and N fixed.
- Uniqueness up to: P-a.s. equality (the paper's convention for equalities); since elements are
  piecewise constant with finitely many pieces, a.s. equality at every grid time is the same as
  indistinguishability. Uniqueness among elements of S_N only. If the Lean identifies processes
  only at grid times, that is equivalent for piecewise-constant processes.
- "Unique solution" read as existence + uniqueness (both), for each source separately.
- Ambiguities: (i) "square integrable process" for a piecewise-constant process: E|X_{t_i}|^2 < inf
  for each i incl. t_N = T (my reading), versus E int_0^T |X_t|^2 dt < inf which would not control
  the value at T; (ii) the martingale property of M on all of [0,T] vs at grid times only (the
  word "Literal" suggests the former, as printed); (iii) whether "adapted" means F_t-adapted on
  [0,T] (as printed) or at grid times.
