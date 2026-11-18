# Reading of the sentence before Theorem 3.1 (arXiv v3, line 1631) -- my interpretation

Context: "efficient" = estimator >= tol implies error >= tol up to a constant (lower bound of
the error by the estimator: Theorem 3.1, error >= E_pi / C, for all N, C depending only on
T, L, needs only (H.1)(2) and a solution); "reliable" = estimator <= tol implies error <= tol
up to another constant (Theorem 3.2, error <= C E_pi, for sufficiently large N, (H.1)).
"Hence, as an efficient and reliable estimator, E_pi is equivalent to the squared L^2-error
between the approximation and the solution of (2.1)."

Claim as I read it: under (H.1) [plus adaptedness under the convention] there are constants
c, C > 0 (two constants allowed: "another multiplicative constant") and a threshold N_0 such
that for all N >= N_0, every approximation in S_N, and the solution (every solution) in S_N:
   E_pi / c  <=  err  <=  C E_pi,
where err is the squared S_N-norm of the difference (the left side of Thms 3.1/3.2):
max_{i<=N}(E|dX_i|^2 + E|dY_i|^2) + sum_{i<N} E|dZ_i|^2 tau_N + E|dM_N|^2.
- Both directions are asserted. The constants are independent of N and the approximation.
- For which grids: the sentence is unqualified, but it is "hence" from Thms 3.1 and 3.2, and
  reliability holds only for sufficiently large N; the fair reading is "for all sufficiently
  large N". A claim for every N would be stronger than what the text supports (and would put
  the reliable half beyond Theorem 3.2).
- "Squared L^2-error": I take it to be the left side of Theorems 3.1/3.2 (the S_N norm used in
  Prop. 2.6's proof). A different error functional (e.g. sum over all i of E|dX_i|^2) would not
  be the paper's.
- Order of quantifiers: constants and threshold after the data (generator, xi_0, driver W or
  family W^N), before N. Whether constants are uniform over drivers is not said here.
- Driver ambiguity (A1) and solution space on whole [0,T] as in my Theorem 3.2 reading.
- Weakest reasonable reading for a refutation: two constants, large N, driver(s) fixed first,
  every solution in S_N.
