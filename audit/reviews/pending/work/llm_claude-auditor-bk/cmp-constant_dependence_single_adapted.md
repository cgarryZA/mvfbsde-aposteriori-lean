# Comparison: spec:MVFBSDE.PaperSpec.constant_dependence_single_adapted

Verdict: faithful with representation choices.

Claim (Remark 3.1): for all T > 0 and all reals alpha, beta_1, beta_2, L, kappa, kappa_1,
kappa_2 there is C > 0 such that for all dimensions n, m, d, every G with spectral norm kappa,
||(G^T G)^{-1} G^T|| = kappa_1 when n <= m (i.e. m >= n) and ||(G G^T)^{-1} G|| = kappa_2 when
m <= n (n >= m), every probability space, filtration, xi_0, generator satisfying (H.1) with
(G, alpha, beta_1, beta_2, L), every driver: exists N_0 with Theorem 3.2's inequality for all
N >= N_0 with that C.
- The list of what C depends on is exactly the remark's: T, alpha, beta_1, beta_2, L, ||G||,
  and the norm(s) of the regime(s), both when m = n. C is chosen before n, m, d ("does not
  depend explicitly on the dimensions"), before xi_0, the generator and the driver. The
  matrices are the printed ones, (G^*G)^{-1}G^* and (GG^*)^{-1}G (spectral norm = operator
  norm of the Euclidean map; Mathlib's totalised inverse is the true inverse in each regime
  since G has full rank).
- kappa_1 is a parameter of C also in the regime n > m where it is irrelevant: since C exists
  for every kappa_1, this is no stronger than a C free of kappa_1 there.
- N_0 chosen after all data: the remark speaks of C only; this is the weakest reading.
- The sentence "similar remarks apply to Prop. 4.x, Thm 4.x, Cor 4.x" is not stated here; it
  concerns other statements (my reading excluded it).

Driver: one process W for every grid, satisfying IsContinuousDriver for every N >= 1, fixed
before C and N_0. This is the single-driver reading the text also supports (W printed with no
index N; Section 4 uses one Brownian motion for all N). It is the constant-family special
case of the per-grid reading: as a proposition it is weaker than the per-grid version (it
excludes the piecewise-constant drivers of Remark 2.1, which cannot satisfy the condition on
every grid). Under that reading it is the printed claim; the per-grid reading is covered by
the "_literal" unit. Coverage partial (one of the two readings of the driver).

Hypotheses: (H.1) plus Generator.IsAdapted. Under the owner's convention (adaptedness is a
standing assumption) this is the paper's claim. Against the printed text alone it adds a
hypothesis (H.1) does not print; the proof of Theorem 3.1 does invoke "the adaptedness of
coefficients", which supports the convention.

## Items common to the Lean statements of this family (checked against my locked reading)

- Setting: n, m, d >= 1, T > 0, a probability space (Omega : Type, P probability), a filtration
  on R (used on [0,T]), xi_0, a generator gen, constants G, alpha, beta_1, beta_2, L, and
  AssumptionH1 (measurability, (1), (2), (3)). (H.1) is a separate unit; here I checked only that
  it is the printed hypothesis list: full-rank G (rank = min m n), sign conditions by regime,
  the expectation form of the monotonicity inequality over square-integrable triples with laws
  P_Theta, Lipschitz in (theta, mu) with W_2 a.s. in omega for all t, xi_0 in L^2(F_0), the
  coefficients at (0, delta_0) in L^2(F_t) for each t and g(.,0,delta_0) in L^2(F_T).
  No adaptedness in the non-"_adapted" units; Generator.IsAdapted (F_t (x) Borel measurability
  in (omega, theta) of b, sigma, f at time t, F_T for g) in the "_adapted" ones.
- Driver: IsContinuousDriver for grid N: W_t in L^2(F_t) for t in [0,T], jointly measurable,
  an F-martingale on [0,T], and E[DW_i DW_i^* | F_{t_i}] = tau_N I_d a.s. for i < N. Matches the
  printed W in M^2(0,T;R^d), martingale, with the grid condition.
- S_N on the whole interval (LiteralInSN): four processes on [0,T], constant on [t_i,t_{i+1})
  for i < N, every value in L^2(F_t), M_0 = 0 a.s., M an F-martingale on [0,T], and M W^* an
  F-martingale on [0,T]. This is Definition 2.1 read on [0,T], as in my reading. The
  approximation (Xa, ...) and the solution (X, ...) both range over it, with the same driver.
- Solution: SolvesScheme on the grid values: a.s. for each i < N the forward and backward
  differences with b, sigma, f at (t_i, Theta_i, law of Theta_i), X_0 = xi_0 a.s.,
  Y_N = g(X_N, law X_N) a.s. Quantified universally ("for every solution"), the weakest reading
  of "where (X^pi, ...) is the solution"; no existence asserted.
- errorSq: sup over i in {0..N} of (E|dX_i|^2 + E|dY_i|^2), plus sum_{i<N} E|dZ_i|^2 tau_N,
  plus E|dM_N|^2. Max outside the expectations, ranges as printed.
- estimator: E|X^_0 - xi_0|^2 + E|Y^_N - g(X^_N, law)|^2 + sup_{i<N} E|X^_{i+1} - X^_0 -
  sum_{j<=i}(b tau_N + sigma DW_j)|^2 + sup_{i<N} E|Y^_{i+1} - Y^_0 + sum_{j<=i}(f tau_N -
  Z^_j DW_j) - M^_{i+1}|^2, with the laws of the grid values Theta^_j. Every term, every
  index range and the place of each max and expectation as printed.
- Quantifiers (Theorem 3.2 shape): data and driver(s) first, then exists C > 0, exists N_0,
  for all N >= max(1, N_0), all approximations in S_N, all solutions in S_N. C is
  independent of N and of the approximation; N_0 may depend on all data, the weakest reading.
- Vacuity: the hypotheses can hold together (e.g. a linear generator of the continuation
  family satisfies (H.1); a piecewise-constant +/- sqrt(tau_N) walk on a filtration constant on
  the cells is a driver for one grid; Brownian motion is one for every grid; deterministic
  degenerate data such as f = g = 0, xi_0 = 0 have the solution 0 in S_N). Not vacuous.

