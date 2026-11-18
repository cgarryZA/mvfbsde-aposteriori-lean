- Row 79 calls the literal clauses "the weakest readings: a smaller solution space in
  universally quantified positions". For Theorem 2.5 the space is also in an existential
  position (existence half), where the whole-interval space is the STRONGER reading.
- The scope line says that under the adapted reading "the claim is the clause with adapted
  coefficients, which is proved". With the whole-interval space, I believe Theorem 2.5 fails even
  for adapted, deterministic coefficients: n = m = d = 1, G = 1, b = -y, sigma = 1 - z, f = 0,
  g(x) = 2x + sin x ((H.1) with beta1 = 1, beta2 = 0, alpha = 1, L = 3), W a Brownian motion with
  its augmented filtration (a valid driver for every grid, usual conditions hold). That filtration
  is left-continuous, so a step martingale on [0,T] is constant: M = 0. The last step then needs
  g(a + (1 - z) w) = y + z w for a.e. w with a, y, z F_{t_{N-1}}-measurable; sin of a non-constant
  affine function is not affine, so z = 1, and then sin(a) = y - 2a + w for a.e. w, impossible. No
  solution for any N. If a clause `wp_bwd_imp_literal_adapted` (or similar) is recorded as
  proved, its hypotheses must exclude this; please check.
