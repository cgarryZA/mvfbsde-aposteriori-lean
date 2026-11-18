# Comparison: lemma_stab_a_priori_exp_adapted_uniform vs Lemma A.2

## The statement
For n, m, G, beta_1, beta_2, L there is C > 0 such that for every space, filtration, T > 0, d,
two generators gen, gen', xi_0, xi_0', alpha with (H.1) for (gen, xi_0) at (G, alpha, beta_1,
beta_2, L), gen' measurable with the (H.1)(3) coefficient part, both adapted, every N >= 1,
lam in [0,1], admissible s, s', xi_0, xi_0' in L^2(F_0), every driving martingale W, every
u, v in S_N solving (2.3) with (gen, s, xi_0) and (gen', s', xi_0') respectively, and every
eps_1, eps_2, eps_3 > 0, `StabAprioriEstimate` holds with C.

## Item by item
- `StabAprioriEstimate`: left side min{1, alpha} E|G dX_N|^2 + sum_{i<N} E[beta_2 |G dX_i|^2 +
  beta_1 (|G^T dY_i|^2 + |G^T dZ_i|^2)] tau_N; right side eps_1 E|G^T dY_0|^2 + (4 eps_1)^{-1}
  E|dxi_0|^2 + eps_2 E|G dX_N|^2 + (4 eps_2)^{-1} E|lam (g - g')(X'_N) + d eta|^2 + sum_{i<N}
  E[eps_2 |G dX_i|^2 + eps_3 (|G^T dY_i|^2 + |G^T dZ_i|^2) + ((4 eps_2)^{-1} + tau)|df_i|^2 +
  ((4 eps_3)^{-1} + tau ||G||^2) |db_i|^2 + (4 eps_3)^{-1} |dsigma_i|^2] tau + C sum_{i<N}
  E[|dX_i|^2 + |dY_i|^2 + |dZ_i|^2] tau^2, with db_i = lam (b - b')(t_i, Theta'_i, Law) +
  dphi_i etc., coefficients of gen and gen' at the second solution; ||G|| the operator norm of G
  on Euclidean spaces (spectral norm). Term by term the printed display. Lower integrals in
  [0, infinity]; ENNReal.ofReal of the nonnegative weights. Matches.
- Hypotheses: (H.1) for the first generator, (H.1)(3) for the second (plus measurability,
  representation), adaptedness of both (convention; needed by the proof's E[Phi_i] = 0). xi_0,
  xi_0' in R^n (the printed R^m is a typo). Matches.
- N >= 1, no threshold: as printed ("N in N").
- C: chosen after n, m, G, beta_1, beta_2, L and before everything else (space, T, d, alpha,
  generators, N, lam, data, solutions, eps). The printed "C_(G, beta_1, beta_2, L), a constant
  depending only on G, beta_1, beta_2, L" says exactly this (n, m as G's dimensions). The proof's
  constant (from ||delta b^lam||^2 and ||delta f^lam||^2 bounds via Lipschitz and W_2 <= L^2
  distance) depends only on these. Matches.
- Solution space (S) and W: universal over more tuples and more driving martingales; stronger.
- Vacuity: hypotheses hold together (linear example with gen' = gen).

## Verdict
Broader: the printed lemma with C uniform as printed, over a larger class of tuples (grid-only
martingale conditions), arbitrary filtrations and all grid driving martingales.
