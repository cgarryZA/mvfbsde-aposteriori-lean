# Comparison: spec:MVFBSDE.PaperSpec.a_prior_time_error_adapted (Lemma A.3)

Quantifiers: for n, m, T, G, alpha, beta_1, beta_2, L, eps_1, eps_2 > 0 there is C > 0 such that for every d, space, setting, xi_0, adapted generator with (H.1) for these constants, rho with (H.2), N >= 1, solution of (1.1) and every discrete solution u: the bound AprioriTimeErrorBound, which is the printed inequality term by term (alpha E|G dX_N|^2 + sum E[beta_2|G dX_i|^2 + beta_1(|G^T dY_i|^2 + |G^T dZ_i|^2)] tau <= sum E[eps_1(|dY_i|^2+|dZ_i|^2) + eps_2|dX_i|^2] tau + C(rho^2 + R_pi) + C sqrt(tau)(sum E[|dX_i|^2+|dY_i|^2+|dZ_i|^2] tau + E|M_N|^2), dZ = Z_bar - Z^pi). C depends on eps and the constants of (H.1) (and on n, m through G), not on rho, the data, the solution or N: the printed dependence. C is also independent of d, which (H.1) fixes: the Lean claims more there than 'constants in (H.1)' if d counts among them (consistent with Remark 3.1's dimension-independence). That part is broader, harmless for the reading.

### Setting: Brownian motion defined for all times (narrower than the paper)
`MVFBSDE.BrownianSetting P d` requires a d-dimensional Brownian motion (LevyStochCalc
MultidimBrownianMotion) on the given space, defined for all times t >= 0, and an initial
sigma-algebra F_0 independent of the sigma-algebra of the whole path (all times). The filtration is
the augmentation of the right-continuous regularisation of F_0 v sigma(W_s : s <= t): on [0,T] this
is the paper's augmented filtration. The paper (l.2373-2379) only has W on [0,T] and F_0 independent
of W on [0,T]. On a space carrying only a Brownian motion on [0,T] (for instance Wiener space on
C[0,T] with trivial F_0) no extension beyond T with increments independent of F_T exists, so such
instances of the paper's statement are not instances of this one. The printed claim can be
recovered from this one by passing to a product extension of the space (all quantities only use
times in [0,T] and transfer), but that argument is not part of the statement. So the unit is
narrower than the printed claim, by the requirement that W extend to all times on the same space
with F_0 independent of the whole path.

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


### Verdict
Narrower: the statement matches the printed claim (read with adapted coefficients) except for the setting, which requires a Brownian motion defined for all times on the given space with F_0 independent of the whole path. The '_on' variant removes that restriction.
