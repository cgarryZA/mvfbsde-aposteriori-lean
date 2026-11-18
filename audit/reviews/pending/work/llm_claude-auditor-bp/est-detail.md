1. ENNReal value with lintegral: E|.|^2 of a nonnegative quantity is in [0, infinity] in the paper as well;
   Lean gives +infinity, not 0, for a non-integrable square, so no spurious smallness.
2. Grid passed as a function t : Fin (N+1) -> R without monotonicity / t_0 = 0 / t_N = T: the estimator's
   formula only uses differences t_{j+1} - t_j and t_j as coefficient arguments; the claims supply the grid
   (uniform pi_N there). Harmless for the definition.
3. Z only at t_0..t_{N-1}: (1.2) never uses Zh at t_N.
4. N = 0: the paper's max over 0 <= i <= N-1 is over an empty set and the grid is not a grid; Lean's empty
   supremum is 0. Outside the paper's domain.
5. law = Measure.map: equals the paper's law for measurable random variables, which every use supplies.
