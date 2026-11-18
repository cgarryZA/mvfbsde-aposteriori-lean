# Comparison: rmk42_modulus_vanishing vs Remark 4.2

Lean: for every generator and every rho with TimeRegularity (monotone, rho(0) = 0, continuous at
0, plus the time bound), rho(T/N) -> 0 as N -> infinity.

Matches assertion (a) of my reading: omegabar(tau_N) vanishes as tau_N -> 0, with omegabar the
modulus of (H.2) and tau_N = T/N. No hypothesis is added (T > 0 is not even needed: for T <= 0
the argument is 0 and rho(0) = 0). Values in [0, infinity], as in (H.2).

Not stated: R_pi -> 0 (in rmk42_rhs_vanishing), the first-order rate under unspecified
structural conditions, and the heuristic conclusion about the estimator.

Verdict: faithful; coverage partial.
