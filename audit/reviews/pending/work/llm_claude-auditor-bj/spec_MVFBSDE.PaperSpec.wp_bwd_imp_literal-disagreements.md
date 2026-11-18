# Disagreements with the author's account: spec:MVFBSDE.PaperSpec.wp_bwd_imp_literal
- Standing assumptions. The author's readings (rows 1 and 42 of the deviations list) agree that a
  refutation counts against the printed claim only if built on a complete space with a complete,
  right-continuous filtration, and row 42 says that for statements where the space comes before
  exists N_0 this is still open. The account of this clause names the witness and records only
  the adaptedness scope ("not addressed" for adapted coefficients); it does not say that the
  witness space and filtration meet the usual conditions. Until a Lean statement of the witness
  shows them (as is done for Theorem 3.1), the refutation refutes the encoding, not the printed
  claim. This is the sole basis of my verdict on this point.
- I agree with the account that the counterexample (non-adapted, jointly measurable coefficients)
  shows the printed hypothesis list of (H.1) insufficient, not the paper's intended claim.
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
