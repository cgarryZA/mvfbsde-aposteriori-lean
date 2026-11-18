### Objects (checked against the shown definitions)
- errCont = err (4.2): max over i < N of the supremum over the closed interval [t_i, t_{i+1}] of
  E|X_t - Xh_i|^2 + E|Y_t - Yh_i|^2, plus sum over i < N of E int_{[t_i,t_{i+1}]} |Z_t - Zh_i|^2 dt.
  No endpoint term Xh_N, Yh_N, as printed. Values in [0, infinity]: the supremum is the paper's
  max and has no empty-set or unboundedness artefact.
- errGrid = err_pi (4.3): max over i in {0..N} (endpoint included), Z part with zBar.
- zBar = tau_N^{-1} E[int_{[t_i,t_{i+1}]} Z_s ds | F_{t_i}] for the setting's filtration; the
  Bochner integral is 0 on the null set of paths where it is not integrable and the conditional
  expectation is that of an integrable variable (Z is progressive with E int |Z|^2 finite), so
  the totalisations do not matter.
- pathRegularity = R_pi (4.4); estimator = (3.1), with Tuple.ofTriple setting M = 0 it is (1.2).
- TimeRegularity = (H.2) with rho : [0,infty] -> [0,infty] monotone, rho(0) = 0, continuous at 0,
  a.s. bound for all t, s in [0,T], states and laws in P_2; rho(tau)^2 computed in [0,infty], so
  a value +infty is allowed as in the paper.
- InSN0 / IsSolution: S^0_N and solutions of (2.1) on the grid (grid-indexed representation of
  piecewise-constant processes; the driving martingale is the Brownian motion at grid times).
  The statements quantify over every discrete solution u, which covers "the solution".
- SolvesMVFBSDE(On): X, Y in M^2 (adapted at each t, jointly measurable, E int |.|^2 finite), Z and
  sigma(Theta) progressive Ito integrands, b and f a.s. time-integrable, equations (1.1) a.s. for
  each t. The statements quantify over every such solution; the paper's unique solution lies in
  this class (an Ito integral needs a progressive integrand, so requiring it adds nothing).
- Generator.IsAdapted: F_t x Borel measurability of (omega, theta) -> b, sigma, f at each t and of g
  for F_T: the adaptedness that the owner's convention makes standing.
- Wasserstein distance: the source has exponent (1/2 : R) (rpow), so W_2 is the usual one.
- Quantifiers: exists C > 0, exists N_0, for all N >= max(1, N_0) (and all triples / trial
  functions / discrete solutions): C and N_0 may depend on everything fixed before (dimensions,
  T, space, setting, xi_0, generator, constants, rho, solution), not on N or the approximation, as
  printed.
