# Comparison: spec:MVFBSDE.PaperSpec.deep_bsde_adapted (Corollary 4.3)

Hypotheses add, for the trial classes given as a family indexed by N (Y_N, Z_{N,i}), measurability (Admissible) and linear growth of every member, for every N: the printed hypotheses (the class depends on N, so a sequence of classes is the right representation). The iterate deepX/deepY/deepZ is (4.5) with exact laws (Xh_0 = xi_0, Yh_0 = y_0(xi_0), Zh_i = z_i(Xh_i), explicit Euler, no martingale term). Conclusion: errCont(iterate) <= C(rho^2 + R_pi + terminal loss), exists C (after the classes, before N), exists N_0, all N >= N_0, all members of the class. C may depend on the classes, which the printed order also allows (the class is fixed before C). Matches.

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
