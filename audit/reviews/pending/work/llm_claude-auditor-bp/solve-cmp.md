Comparison of `SolvesMVFBSDEOn S xi0 gen X Y Z` with (1.1) and the Section 4 description of "the solution
(X, Y, Z) in M^2 to (1.1)".

Setting: S : BrownianSettingOn P T d (d independent real Brownian motions on [0, T], an initial sigma-algebra
independent of them; filtration = augmentation of F_0 v sigma(W_s, s <= t)). This is Section 4's setting. The
Introduction names no filtration; since (1.1) is only used in Section 4 claims, fixing Section 4's setting
is faithful to both descriptions (the Introduction's W is a d-dim standard BM, which S provides).

Matches:
- X, Y in M^2 (InM2: F_t-adapted for each t in [0, T], jointly measurable, E int_0^T |.|^2 ds < infinity);
  Z an Ito integrand (jointly measurable, progressively measurable, E int |Z|^2 < infinity), which implies Z in
  M^2.
- Forward equation: for every t in [0, T], X_t = xi_0 + int_{[0,t]} b(s, X_s, Y_s, Z_s, Law(X_s, Y_s, Z_s)) ds +
  J_t a.s., J_t the Ito integral of sigma(s, ..., Law(...)) against W on [0, t] (row a: sum_j int sigma_{aj} dW^j,
  i.e. matrix times dW). "For each t, a.s." - my reading of the printed "for all t" with the paper's a.s.
  convention.
- Backward: for every t in [0, T], Y_t = g(X_T, Law X_T) + int_{[t,T]} f(...) ds - (J^Z_T - J^Z_t) a.s.; sign and
  limits as printed; g random and with the law of X_T alone; terminal and initial conditions follow at t = T,
  t = 0.
- Laws: the joint law of (X_s, Y_s, Z_s) at every s (printed text); pointwise in s, as printed.
- Well-definedness made explicit (implicit in the paper): sigma(s, Theta_s, Law Theta_s) is an Ito integrand,
  b and f along the solution are pathwise Lebesgue integrable on [0, T] a.s. So the Bochner ds-integrals are
  never totalised to 0 on a non-integrable integrand (integrability is a field), and the Ito integral is
  characterised as the L^2 limit of elementary integrals of every adapted simple approximating sequence,
  which determines it a.s. for the progressive square-integrable integrands required.
- Uniqueness ("the solution") is not part of the predicate: correct for a predicate "solves"; claims that
  say "the solution" then speak of any solution (equivalent under the uniqueness Section 4 asserts).
- (H.1) is not built in (it is each claim's hypothesis), nor is xi_0 in L^2(F_0) - correct for "solves".

Representation choices (detail): progressive measurability of Z and sigma(...) asked as part of the solution;
pathwise integrability of b, f; the stochastic integral via approximation (library notion
`SimplePredictable`, whose definition `show` does not print); laws as Measure.map on Triple = R^{n+m+md};
the time-T law (printed for t in [0, T)) used at s = T only on a null set of times.
