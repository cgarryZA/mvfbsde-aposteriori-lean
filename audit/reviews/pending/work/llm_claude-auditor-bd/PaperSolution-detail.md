Excluded by Lean: triples (X,Y,Z) in M^2 solving the equations in the paper's sense for which, at
some time t (necessarily in a Lebesgue-null set), Law(X_t,Y_t,Z_t) has infinite second moment and
omega -> sigma(omega, t, Theta_t(omega), Law Theta_t) (sigma's value off P_2, which the paper does not
define) is not F_t-measurable, or for which the map (omega,s) -> sigma(...) fails joint
measurability on that null time set. Such triples are excluded by `sigma_mem` (InM2.adapted is
asked at every t, InM2.measurable for the uncompleted product). Every paper solution has an
equivalent representative (Z set to 0 on that null set) that is admitted. Fix: ask
`sigma_mem` of the integrand only up to a dt-null set of times / for a version, or evaluate the
coefficients only at times where the law is in P_2, or record the representative argument.
Also unverified here: density of the library's step integrands (`SimplePredictable`), on which
the non-vacuity of `IsItoIntegralAt` rests.
