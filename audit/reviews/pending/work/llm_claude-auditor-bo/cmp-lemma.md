# Comparison: spec linear_existence_literal vs Lemma 2.3

Form: PRINTED form. Solution space LiteralInSN: processes on R x Omega, cell-constant on each
[t_i, t_{i+1}), each value in L^2(F_t) for t in [0,T], M_0 = 0 a.s., M a martingale on [0,T]
(conditional expectations for all 0 <= s <= t <= T), and (M_t W_t^*) a martingale on [0,T]: this
is Definition 2.1 read literally (continuous-time conditions). Driver IsContinuousDriver: W_t in
L^2(F_t) on [0,T], jointly measurable, martingale on [0,T], conditional covariance tau_N I_d at
grid times: the paper's W. The family W : N -> driver, one for each N >= 1, is a harmless reading
of "for all N" with a given W (a single W good for all N is an instance: W N = W).

Statement: forall n,m,d,T, probability space, filtration, beta_1,beta_2 >= 0, G of full rank,
xi_0 in L^2(F_0), drivers, N >= 1, admissible sources, any generator: exists a solution in the
literal S_N of (2.6) with lambda = 0. Matches my reading exactly: no assumption on the generator
(it is multiplied by 0), no H.1 constraints on beta's, only existence.

Difference: the Lean drops completeness of P and the usual conditions (completeness,
right-continuity) of the filtration, so it asserts the claim over a larger class of settings:
broader. A refutation of this proposition refutes the printed lemma only if its counterexample
uses a complete, right-continuous filtration. My own counterexample (Brownian driver with its
augmented filtration, beta_1 = beta_2 = 0, eta = B_s^2 with 0 < s < t_1) is of that kind, so
the printed lemma is false and a refutation in-scope exists; whether the author's refutation is
in-scope is for step 3.

On the paper: I agree that in the printed [0,T] space the existence claim is false (reading
file, section "Can existence hold in the printed space").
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
