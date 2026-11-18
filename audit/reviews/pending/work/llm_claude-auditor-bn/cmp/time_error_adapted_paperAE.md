# Proposition 4.1 vs `time_error_adapted_paperAE`

Conclusion: `errGrid(X,Y,Z; u.X,u.Y,u.Z) + E|u.M_N|^2 <= C (rho(tau_N)^2 + R_pi(X,Y,Z))`.
errGrid with u in place of the approximation is exactly the left side of Proposition 4.1:
max over i in {0..N} of E|X_{t_i} - X^pi_i|^2 + E|Y_{t_i} - Y^pi_i|^2, plus
sum_{i<N} E|Zbar_i - Z^pi_i|^2 tau_N; plus E|M^pi_N|^2. Right side as printed.
Quantifiers: exists C > 0, exists N_0, for all N >= N_0 (and N >= 1), for all u with
`IsSolution` (grid S_N and the scheme (2.1) driven by the grid values of W). C and N_0 do not
depend on N or u; this is "for all sufficiently large N" with C before N, as printed.

Differences:
- The solution of (2.1) is any u in the grid version of S_N (martingale and strong
  orthogonality of M asked at the grid times) rather than "the" solution in S_N of
  Definition 2.1. The paper's solution belongs to this class (the conditions on [0,T] imply the
  grid ones), so the Lean statement asserts the bound for at least the paper's solution, and
  for any further grid solution as well: broader. It does not assume existence or uniqueness.
- Hypotheses: as in the common block; none goes beyond (H.1), (H.2), the Brownian setting and
  the adaptedness convention. Not vacuous: n = m = d = 1, b = sigma = 0, f = x, g = x, G = 1
  (alpha = beta_2 = 1, beta_1 = 0) with X = xi_0, Y_t = (1+T-t) xi_0, Z = 0 meets every
  hypothesis together.
