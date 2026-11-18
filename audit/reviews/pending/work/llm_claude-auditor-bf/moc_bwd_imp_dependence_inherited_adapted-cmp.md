# Comparison: moc_bwd_imp_dependence_inherited_adapted vs Proposition 2.4 (both readings)

## The statement
For n, m > 0, T > 0, G, alpha, beta_1, beta_2, L there are C > 0 and c_0 in (0, 1) such that
(i) `UniformStabilityAdapted ... C` (the statement of stab_exp_dependence_adapted with this C) and
(ii) for every d > 0, space, filtration, xi_0, adapted generator with (H.1) at these constants,
every N_0 >= 1 from which the grid estimate of Proposition 2.1 holds with this C, every
N >= N_0, every W, every lam_0 in [0, 1) with unique solvability for every source: unique
solvability on [lam_0, lam_0 + c_0] cap [0, 1] for every source.

## Item by item
- c_0: before d, the space, xi_0, the generator, N, W, lam_0: "depending only on T, L, G,
  alpha, beta_1, beta_2" and independent of lam_0. Matches.
- N_0: any threshold from which Proposition 2.1 holds with the uniform constant C asserted in
  (i). This is "the natural number in Proposition 2.1" read as in the paper's proof (C of
  Proposition 2.1 depending only on the constants; c_0 = 1/sqrt(2C)): between my readings R1
  (any witness, any C) and R2 (the proof's number); it includes the proof's number, since the
  proof's N_0 gives the estimate with the proof's C. Not vacuous: (i) guarantees a witness for
  every generator.
- Conjunct (i) asserts Proposition 2.1 with the dependence of C: an extra conclusion not printed
  in Proposition 2.4 but printed (as discussed for stab_exp_dependence_adapted) elsewhere;
  harmless strengthening.
- Everything else: common sections (S, W).

## Verdict
Mismatched, for the solution space (S) only; apart from it this is the closest rendering of the
printed proposition (tied N_0, dependence of c_0), slightly broader by conjunct (i) and by
uniformity in W.
