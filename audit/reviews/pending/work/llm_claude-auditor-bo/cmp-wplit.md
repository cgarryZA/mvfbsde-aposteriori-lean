# Comparison: spec wp_bwd_imp_literal_adapted vs Theorem 2.5

Form: PRINTED form (solution space LiteralInSN: martingale and orthogonality on [0,T]), with
adapted coefficients (declared convention). Driver: a family of continuous-time drivers W N,
one for each N >= 1, fixed before N_0 (N_0 may depend on the family: matches the paper, where W
is part of the setting).

Statement: H1 + adaptedness, drivers -> exists N_0 >= 1, forall N >= N_0: existence in the literal
S_N of a solution of (2.1) (with W N) AND uniqueness (grid values a.s. equal, which for
cell-constant processes is equality on [0,T]). Existence and uniqueness: both present.

Drivers for every N >= 1 rather than only for large N: harmless, since a driver for the grid of
kN is also a driver for the grid of N (cross terms vanish by the martingale property, the k
conditional covariances add up by the tower property), and every N has a multiple >= N_0. So
the hypothesis is implied by "W is a driver for all large N" under either reading of W.

Difference: completeness of P and the usual conditions of the filtration are dropped: broader. A
refutation refutes the printed theorem only if its counterexample satisfies the usual conditions.
My own counterexample (Brownian driver B, augmented Brownian filtration, b = sigma = 0,
f(x) = x, g(omega, x) = x + B_T(omega)^2; alpha = beta_2 = 1, beta_1 = 0, adapted): in that
filtration M must vanish, X = xi_0 is F_0-measurable, and conditioning the backward equation on
F_{t_1} gives B_{t_1}^2 + T - t_1 = a + c B_{t_1} with a, c deterministic, impossible, for every
N. It satisfies the usual conditions, so the printed existence part is false in-scope. Uniqueness is true in either space (Corollary 2.2).
### Items checked that are common to the units (my comparison)

- Grid, step size: gridTime k = k * (T/N), N >= 1; Fin N for i < N, Fin (N+1) for i <= N. Match.
- SolvesLambda: forward, backward, initial and terminal equations of (2.6) term by term, with
  G^* as G.transpose, (1-lam) beta_1 (-G^* Y_i), (1-lam) beta_1 (-G^* Z_i) (n x d), (1-lam) beta_2 G X_i,
  (1-lam) G X_N + lam g(X_N, Law X_N) + eta; Theta_i = (X_i, Y_i, Z_i), law = pushforward.
  Match. SolvesScheme is (2.1) term by term. Match.
- Sources: grid values phi_i, psi_i, gamma_i in L^2(F_{t_i}), eta in L^2(F_T). Only grid values
  of the paper's M^2 sources enter the system, and every grid family is the grid values of a
  cell-constant M^2 process, so this is a harmless representation.
- AssumptionH1: constants conditions (full rank as rank = min m n, alpha, beta signs and the
  m<n / m>n cases), monotonicity inequality and terminal inequality as Bochner integrals over all
  L^2 triples (integrands are integrable under the other parts of H1: measurability of
  (omega,theta) maps, a.e. Lipschitz, L^2 at zero), Lipschitz with W_2 on P_2 (laws of L^2
  variables are in P_2, so values of the coefficients off P_2 never matter), integrability at
  (0, delta_0) for every t in [0,T] in L^2(F_t) (the paper's "M^2" read pointwise in t, which is
  what the scheme needs at grid times), xi_0 in L^2(F_0). The paper's meaningless "for P-a.s.
  omega" in (H.1)(1) is dropped. Measurability asked jointly in (omega, theta) for each fixed
  (t, mu): weaker than joint measurability in all arguments (broadens, harmless).
  IsAdapted: F_t (x) Borel measurability for each t and mu in P_2, g with F_T: the declared
  convention. Match.
- Probability space and filtration: Lean takes any probability space and any filtration indexed
  by R; the paper assumes P complete and F complete and right-continuous. Lean is broader here.
- Uniqueness: Tuple.AEEq = a.s. equality of every grid value; S_N elements are cell-constant, so
  this is equality of the processes on [0,T]. Match.
- No totalised operation can matter: T/N with N >= 1; W_2's toReal only on P_2 laws.
