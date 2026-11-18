# Comparison: spec wp_bwd_imp_adapted vs Theorem 2.5

Form: CORRECTED form. InSN: grid values X_i, Y_i, M_i (i <= N), Z_i (i < N) adapted to F_{t_i}
and L^2, M_0 = 0 a.s., M a martingale for (F_{t_i})_i, (M_i W_i^*) a martingale for (F_{t_i})_i:
the grid solution space of the declared correction. Coefficients adapted (declared convention).

Statement: forall setting, generator, constants with H1 and adaptedness, exists N_0 >= 1, forall
N >= max(1, N_0), forall grid driver W for N: existence AND uniqueness (a.s. equality of grid
values) of a solution of (2.1) in S_N. Existence and uniqueness: both present. Threshold: "for all
sufficiently large N" as exists N_0 forall N >= N_0. Match. Driver condition for N: present.

Differences beyond the two declared corrections, all in the direction of a stronger statement:
1. Driver: Lean asks only a grid martingale W_0..W_N (adapted to F_{t_i}, L^2, E_i[W_{i+1}] = W_i,
   conditional covariance tau_N I_d). The paper's W is a martingale in M^2(0,T) on all of [0,T];
   its grid values are such a grid driver. Lean covers more drivers.
2. N_0 is chosen before W (uniform over all drivers for each N); in the paper W is part of the
   setting, so N_0 may depend on it. Lean is uniform.
3. Usual conditions (completeness, right-continuity) and completeness of P dropped.
Everything else matches (shared-checks below). Not "faithful to the correction", because 1-3 differ;
they broaden.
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
