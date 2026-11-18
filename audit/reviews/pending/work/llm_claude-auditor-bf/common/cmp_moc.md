## Common to the four Proposition 2.4 units

- Hypotheses on the generator: `AssumptionH1` with xi_0 (measurability, (H.1)(1)-(3), xi_0 in
  L^2(F_0)) plus adaptedness. Matches; xi_0 fixed, as in my reading.
- The hypothesis on lam_0 in [0, 1): for every admissible source s = (phi, psi, gamma, eta),
  (2.3) with lam_0, xi_0, gen, s, W has a solution in S_N and any two solutions agree a.s. at
  grid indices. The conclusion: the same for every lam in [lam_0, lam_0 + c_0] cap [0, 1] and
  every s, with c_0 in (0, 1). "There exists lam_0 with P(lam_0); then ... lam_0 ..." is
  rendered as "for all lam_0, P(lam_0) implies ...": equivalent. Interval and ranges match.
- N fixed with N >= N_0 before the hypothesis: matches. W quantified after N: uniform (W);
  for the shape "for all W, hypothesis(W) implies conclusion(W)" this is stronger than one
  fixed W per grid.
- Solution space (S): hypothesis and conclusion are existence-and-uniqueness statements in the
  grid space. Against the literal Definition 2.1 neither direction holds: grid existence is
  weaker and grid uniqueness stronger, in hypothesis and conclusion alike. Read literally, the
  paper's version is vacuous for filtrations carrying information strictly between grid times
  (the hypothesis fails already at lam_0 = 0 for an eta revealed mid-interval, by the argument
  of the common note), so the literal and the grid statements say different things there.
- Vacuity of the Lean: the hypothesis can hold (at lam_0 = 0, by the discrete Lemma 2.3, in the
  grid space), so the implication is not vacuous.
