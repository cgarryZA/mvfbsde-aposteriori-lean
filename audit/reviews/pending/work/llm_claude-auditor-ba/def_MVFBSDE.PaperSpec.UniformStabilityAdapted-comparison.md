# Comparison: PaperSpec.UniformStabilityAdapted (n, m, T, G, alpha, beta1, beta2, L, C)

Lean: for every d > 0, every probability space (Omega : Type, P), every filtration F and every
generator gen with IsMeasurable, MonotonicityH1 (G, alpha, beta1, beta2), LipschitzH1 (L),
CoeffIntegrability and IsAdapted, there is N0 >= 1 with StabilityFromAdapted P F T gen G beta1 beta2 N0 C.

Against my reading of Proposition 2.1 (exists N0, C, then for all ...):
- Order of quantifiers: in the Lean, C is a parameter fixed before d, Omega, P, F and the generator; only
  N0 is chosen after the generator. So "exists C, UniformStabilityAdapted ... C" says C depends only on
  (n, m, T, G, alpha, beta1, beta2, L): uniform in the generator, the dimension d, the probability space,
  the filtration (and W, which StabilityFromAdapted quantifies per N). Proposition 2.1 as printed only
  gives C (and N0) for the given generator. The uniform form is not printed in Proposition 2.1; it is
  what Proposition 2.4 presupposes (c0 "depending only on T, L, G, alpha, beta1, beta2", obtained from
  Prop 2.1's C in the proof) and what Remark 3.1 says for the related Theorem 3.2 constant. As a
  proposition it is stronger than Prop 2.1 and implies it (fix the generator; take the uniform C and the
  N0 given). N0 may still depend on the generator; that is weaker than a uniform N0 but matches Prop 2.1
  and Prop 2.4 ("N0 the natural number in Prop 2.1", N >= N0 fixed afterwards).
- Hypotheses on the generator: (H.1) preamble measurability, (1), (2), (3) on the coefficients, plus
  IsAdapted (the standing assumption). (H.1)(3) also lists xi0 in L^2(F_0); the Lean carries xi0 inside
  StabilityFromAdapted. No completeness or right-continuity of F, no Brownian structure: fewer
  hypotheses than the paper's setting, so broader.
- d > 0 and N0 >= 1: the paper's d, N0 are in the naturals starting at 1: matches.
- Inherits from StabilityFromAdapted: grid S_N and grid driver (broader), drift term in reading (a),
  R^n for xibar_0.
Verdict: broader (uniform constant; fewer hypotheses on F; grid S_N), coverage full for the arXiv clause
in reading (a). A note for any refutation: a counterexample to the uniform form would not refute the
printed Prop 2.1 (whose C may depend on the generator).
