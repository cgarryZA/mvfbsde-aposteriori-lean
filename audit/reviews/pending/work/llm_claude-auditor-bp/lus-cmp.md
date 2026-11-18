Comparison of `PaperSpec.LiteralUniquelySolvable` with "for any given sources ... (2.3) with lambda = lambda_0
admits a unique solution in S_N" (Proposition 2.4's hypothesis; and its conclusion with lambda~).

Matches:
- Quantifier: for every source s with Sources.Admissible (phi, psi, gamma at grid times t_i F_{t_i}-measurable
  and L^2; eta F_T-measurable and L^2). xi_0, generator, G, beta_1, beta_2, N, lam, W fixed parameters - as in
  the paper (xi_0 is not quantified there).
- Existence: there exist X, Y, Z, M : R -> Omega -> ... with LiteralInSN (Definition 2.1 as PRINTED: step
  processes on [t_i, t_{i+1}) for i < N, X_t, Y_t, Z_t, M_t F_t-measurable and in L^2 for every t in [0, T],
  M_0 = 0 a.s., M a martingale on all of [0, T] in continuous time, M W^* a martingale on [0, T]) and whose
  grid values solve (2.3) (SolvesLambda): forward with (1-lam) beta_1 (-G^T Y_i) + lam b + phi_i times tau_N
  plus ((1-lam) beta_1 (-G^T Z_i) + lam sigma + psi_i) Delta W_i; backward with -((1-lam) beta_2 G X_i + lam f +
  gamma_i) tau_N + Z_i Delta W_i + Delta M_i; X_0 = xi_0; Y_N = (1-lam) G X_N + lam g(X_N, Law X_N) + eta; all a.s.;
  coefficients at t_i = i T/N with the joint law of (X_i, Y_i, Z_i). All signs and factors checked.
- Uniqueness: any two such solutions in the literal S_N have a.s. equal values at every grid time (AEEq on
  X, Y, M at t_0..t_N and Z at t_0..t_{N-1}).

Representation choices (detail): sources as grid families; uniqueness at grid times; strong measurability
for adaptedness; M_0 = 0 a.s.; "square integrable" read pointwise in t.
The predicate is about the printed (continuous-time martingale) space, which is what "Literal" says; whether
the existence part can hold there is a matter for the claims, not this definition.
