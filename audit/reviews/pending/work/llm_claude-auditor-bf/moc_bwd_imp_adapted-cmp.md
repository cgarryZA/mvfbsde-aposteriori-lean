# Comparison: moc_bwd_imp_adapted vs Proposition 2.4 (arXiv v3; journal 2.7)

## The statement
For the setting and an adapted generator with (H.1) and xi_0: there is N_0 >= 1 such that for
all N >= N_0, every driving martingale W, every lam_0 in [0, 1) at which (2.3) is uniquely
solvable for every admissible source, there is c_0 in (0, 1) such that (2.3) is uniquely
solvable for every lam in [lam_0, lam_0 + c_0] cap [0, 1] and every admissible source.

## Item by item
- N_0: a fresh existential threshold ("there exists N_0 such that"), not tied to Proposition 2.1
  (reading R3 of my reading). The printed "N_0 the natural number in Proposition 2.1" asserts
  the conclusion from the stability threshold on; R3 asserts it only from some threshold. Weaker
  than printed.
- c_0: chosen after N, W and lam_0; the printed "depending only on T, L, G, alpha, beta_1,
  beta_2" (and "independent of lam_0" in the sentence before) is dropped. Weaker than printed.
  (Remark of mine: once the conclusion holds it holds for every c_0 in (0,1), so the dependence
  clause has little logical content; it is still printed and absent here.)
- Everything else: common section (S, W, hypotheses), see cmp_setting.

## Verdict
Mismatched: the solution space (S) makes the Lean's existence-and-uniqueness hypothesis and
conclusion different from the printed ones in both directions (and the literal printed one is
degenerate for filtrations finer between grid times); in addition the Lean drops the link of N_0
to Proposition 2.1 and the dependence of c_0, both of which weaken it. It establishes the
discrete-filtration method-of-continuation step from some threshold with some step size.
