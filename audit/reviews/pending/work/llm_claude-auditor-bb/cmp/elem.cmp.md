Lean: `elemIntegral w G t omega = sum_{i<N} xi_i(omega) (w_{t_{i+1} min t} - w_{t_i min t})` for G
a `SimplePredictable Omega T` (LevyStochCalc): partition 0 = t_0 < ... < t_N <= T, coefficients
xi_i bounded and m0-measurable, step process xi_i on (t_i, t_{i+1}]; adaptedness (xi_i
F_{t_i}-measurable) is a separate hypothesis where it is used (IsItoIntegralAt).
Paper: the Ito integral is (implicitly, standard) the L^2 limit of such elementary integrals; the
discrete schemes use exactly Z_i Delta W_i, which is this sum on a one-step integrand.
Matches: left-point (Ito) evaluation, increments stopped at t, coefficient times increment.
Bounded coefficients: the standard class of approximants, dense in the paper's class of
integrands, so nothing is lost. Verdict: faithful, coverage full. Note: the structure
`SimplePredictable` is a dependency's definition that `review show` did not display; I read it
after locking.
