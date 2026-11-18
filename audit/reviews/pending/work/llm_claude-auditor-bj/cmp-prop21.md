## Proposition 2.1 specifics

- Quantifier order: hypotheses on (b, sigma, f, g) with G, alpha, beta1, beta2, L, then the
  driving martingale(s) W, then exists N_0 >= 1, exists C > 0, forall N >= N_0, lambda in [0,1],
  first tuple in S_N with its sources and xi_0 solving (2.3), second tuple with ANY generator gen'
  satisfying only measurability and (H.1)(3), its sources and xi_0' solving (2.3) with the same
  lambda, then the estimate. N_0, C may depend on W (fixed before them): the weakest reading I
  locked; they do not depend on N, lambda, the tuples, gen', the sources. As printed.
- LHS `errorSq`: sup over i in {0..N} of (E|X_i - X'_i|^2 + E|Y_i - Y'_i|^2) + sum_{i<N}
  E|Z_i - Z'_i|^2 tau + E|M_N - M'_N|^2, in [0, oo]. RHS: C times [E|xi_0 - xi_0'|^2
  + E|lam (g - g')(X'_N, law X'_N) + eta - eta'|^2 + sum_{i<N} (f-term + drift term + sigma-term)
  tau], coefficient differences along the SECOND (barred) solution Theta'_i = (X'_i, Y'_i, Z'_i).
  Matches the printed order and placement.
- `meanSq` is a lintegral in [0, oo]: a non-square-integrable difference (possible for gen', which
  has no Lipschitz bound) gives +oo, as in the paper; no totalisation to 0.
- The tuple equations `literalTuple ... = u` only name the grid tuples.
