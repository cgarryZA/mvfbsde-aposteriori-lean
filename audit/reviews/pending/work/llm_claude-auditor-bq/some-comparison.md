# Comparison: rmk22_LQ_some vs Remark 2.2 (LQ sentence)

Lean: there are x0, T, c_alpha, s, c_x, hbar > 0 and c_g such that for every probability space
with a one-dimensional Brownian setting, the generator of (5.1) (b = -(1/c_alpha) y, sigma = s,
f = c_x x + (hbar/c_alpha) E[Y], g = c_g x) with X_0 = x0 satisfies AssumptionH1 for some
G, alpha, beta_1, beta_2, L.

Against the remark (my reading: hedged, existential/typical, not universal):
- Matches the existential reading for mean field games: an LQ mean field game (Section 5.1's,
  identified as such by the paper) whose SMP system is a linear MV-FBSDE satisfying (H.1). The
  generator matches (5.1) exactly (checked term by term, including dY = -f dt and the law
  entering through E[Y]).
- Not stated: the control-problem half of "stochastic control problems and mean field games";
  the mechanism (concavity of the Hamiltonian); the second sentence on G and zero-sum games
  (motivational). The LQ/SMP provenance is not formalised: it is carried by the choice of the
  generator, which the paper itself identifies as an LQ MFG's Pontryagin system.
- Not a universal claim, and the Lean does not make one: correct.
- Restriction to Brownian settings: the remark is in Section 2's general setting; (H.1) for
  this generator holds on any filtered probability space (constant xi_0, deterministic
  coefficients). Restricting to Brownian settings makes the existential weaker and is vacuous
  if no BrownianSetting P 1 exists for any Omega : Type; that rests on the library definition
  of a multidimensional Brownian motion, which I did not check. I take the example's own
  setting as a harmless representation, with this caveat.
- c_g is existentially chosen with no sign condition: fine for an existential.

Verdict: faithful with representation choices; coverage partial (the MFG half only).
