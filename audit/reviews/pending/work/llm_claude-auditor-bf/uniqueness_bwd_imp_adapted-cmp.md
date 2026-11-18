# Comparison: uniqueness_bwd_imp_adapted vs Corollary 2.2 (arXiv v3; journal 2.5)

## The statement
For n, m, d > 0, T > 0, any space, filtration, and generator with measurability, (H.1)(1),
(H.1)(2), the coefficient part of (H.1)(3) and adaptedness: there is N_0 >= 1 such that for all
N >= N_0, every driving martingale W of pi_N, lam in [0,1], admissible sources s and xi_0 in
L^2(F_0; R^n), any two u, v in S_N solving (2.3) with (gen, s, xi_0, W) agree: X_i, Y_i, M_i
a.s. for i <= N and Z_i a.s. for i < N.

## Item by item
- Hypotheses: (H.1) for the generator (xi_0 of (H.1)(3) quantified with the data, as the
  Corollary does) plus adaptedness (convention). Matches.
- Quantifiers: N_0 after the generator and setting, before N, lam, data: as printed. W after
  N_0: uniform in W, more than printed (W).
- "At most one solution": equality a.s. at every grid index of X, Y, M and of Z at i < N. The
  Lean's Z has no N-th value, so the Z_N caveat of my reading does not arise; this is the
  intended reading. Equality a.s. at each of finitely many indices is the paper's equality of
  the (piecewise constant) processes.
- Solution space on the grid (S): uniqueness among more tuples; stronger. True by the paper's
  argument (Proposition 2.1 with equal data), which uses only grid-time properties.
- Vacuity: as for stab_exp_adapted, hypotheses hold together, and solutions exist (linear case).

## Verdict
Broader: the Corollary's uniqueness among a larger class of tuples, uniformly in the driving
martingale, for arbitrary filtrations.
