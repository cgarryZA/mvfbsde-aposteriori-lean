Comparison of `PaperSpec.UniformStabilityAdapted n m T G alpha beta1 beta2 L C` with Proposition 2.1 (and with
Prop 2.4 / Remark 3.1 on what the constants depend on).

What it says: for every d > 0, every probability space (Omega : Type, P probability), every filtration F, every
generator gen that is measurable, satisfies (H.1)(1) with exactly (G, alpha, beta1, beta2) (MonotonicityH1,
including the side conditions on the constants and full rank of G), (H.1)(2) with L, (H.1)(3) integrability,
and is ADAPTED: there is N0 >= 1 with StabilityFromAdapted P F T gen G beta1 beta2 N0 C (reviewed separately: the
estimate for every N >= N0, every grid driving martingale, all solutions in the grid S_N, every adapted
measurable integrable second generator, drift term read lam(b - b') + phi - phi').

Quantifier order: C is a PARAMETER fixed before d, the space, the filtration, the generator; N0 is chosen
after them. So "exists C > 0, UniformStabilityAdapted ... C" says: one constant C depending only on
(n, m, T, G, alpha, beta1, beta2, L) works for every setting and generator with those constants, and N0 may depend
on everything. Prop 2.1 as printed says: for the (one) generator of the setting, there exist N0 and C - C may
depend on the generator, W, F, d. Remark 3.1 says the C of Prop 2.1's proof depends only on T, alpha,
beta's, L and norms of G, not explicitly on m, n, d; Prop 2.4 says its c_0 (= 1/(2C) in its proof) depends only on
T, L, G, alpha, beta's. So the uniform-in-setting C is what Remark 3.1 and Prop 2.4 assert, and is stronger
than Prop 2.1's printed existential; the universal over (Omega, P, F, d) also replaces Prop 2.1's single fixed
setting.

Differences from the printed Prop 2.1:
1. Uniformity of C over all settings and generators with given constants (stronger; supported by Remark
   3.1 / Prop 2.4, not printed in Prop 2.1). N0 not uniform (as printed).
2. Arbitrary filtration (not asked complete or right-continuous) and arbitrary probability space: more
   general than the notation section's setting (stronger).
3. First generator: (H.1) + measurability + adaptedness (standing convention); xi_0 not fixed (as in Prop
   2.1, which quantifies it).
4. Inherits from StabilityFromAdapted: drift-term reading (a), second generator adapted and measurable,
   all grid driving martingales, grid S_N.
5. Omega restricted to Type 0 (harmless).

Verdict: broader - a stronger, uniform-constant form of Prop 2.1's conclusion; instantiating at the paper's
setting and generator gives "exists N0, and the estimate with constant C", i.e. Prop 2.1 with that C. Note that
it is stronger than what Prop 2.1 PRINTS: a clause stating "exists C, UniformStabilityAdapted C" as Prop 2.1
asserts Remark 3.1's dependence claim too.
