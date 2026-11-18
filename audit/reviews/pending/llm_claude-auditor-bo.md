# Review report: reviewer llm:claude-auditor-bo (Section 2 existence results, arXiv v3)

Model reviewer of the author's family: any acceptance needs --accept-same-family; not a human review.

Skipped: spec:MVFBSDE.PaperSpec.linear_existence was not in the open queue (`review status`), so it
was not reviewed.

On the paper: I agree, from my own reading, that with Definition 2.1's conditions on [0, T] the
existence claims are false in admissible settings (a Brownian driver with its augmented
filtration forces the orthogonal martingale M to vanish; a non-linear terminal value is then not a
discrete stochastic integral). Printed Proposition 2.4 (an implication) is not refuted by this.

| Unit | Form | Verdict | Decisive reason |
|---|---|---|---|
| linear_existence_literal | printed | broader | exact Lemma 2.3 (lambda = 0, any generator, beta's >= 0, full-rank G, existence only); drops the usual conditions of the filtration |
| wp_bwd_imp_adapted | corrected | broader | existence and uniqueness, exists N_0; additionally grid-only driver, N_0 uniform over drivers, no usual conditions |
| wp_bwd_imp_literal_adapted | printed | broader | existence and uniqueness in the [0,T] space; drops usual conditions |
| moc_bwd_imp_adapted | corrected | mismatched | c_0 chosen after lambda_0 and N; N_0 fresh, not Prop 2.1's |
| moc_bwd_imp_dependence_adapted | corrected | narrower | c_0 depends only on the constants (as printed); N_0 fresh, so N between the thresholds lost |
| moc_bwd_imp_inherited_adapted | corrected | mismatched | N_0 tied to Prop 2.1; c_0 after lambda_0 and N |
| moc_bwd_imp_dependence_inherited_adapted | corrected | broader | full statement (c_0 from constants, N_0 a Prop 2.1 threshold with C), plus an extra conjunct asserting a uniform Prop 2.1 |
| moc_bwd_imp_literal_adapted | printed | mismatched | c_0 after lambda_0, N; N_0 fresh; adds drivers for every N, which likely makes it vacuous on in-scope settings |

## Problems

- moc_bwd_imp_adapted (mismatched): `∃ c₀` sits after `N`, `W`, `lam₀`, so c_0 may depend on
  lambda_0 and N; the paper says c_0 depends only on T, L, G, alpha, beta_1, beta_2 (independent of
  lambda_0). N_0 is existential, not Proposition 2.1's. Fix: as in dependence_inherited.
- moc_bwd_imp_dependence_adapted (narrower): N_0 is existential, so the claim for N between
  Proposition 2.1's threshold and the fresh one is lost. Fix: assume StabilityFromAdapted(N_0, C).
- moc_bwd_imp_inherited_adapted (mismatched): c_0 after lambda_0 and N. Fix: put c_0 first, as a
  function of the constants.
- moc_bwd_imp_literal_adapted (mismatched): same two weaknesses, plus the hypothesis that the
  setting carries a continuous-time driver for EVERY N >= 1. Prop 2.4 concerns one N; settings with
  a driver only for that N are the ones in which the printed literal hypothesis can hold, and there
  the printed literal Prop 2.4 is plausibly true by the paper's contraction argument. The author's
  own account reports the clause vacuous at lambda_0 = 0 "on every space with a family of drivers".
  Fix: quantify one driver for the given N; c_0 first; N_0 from Prop 2.1.
- (Not problems, but strengthenings to record in the accounts) the grid-form units take a grid-only
  driver and choose N_0 before the driver; all units drop completeness and right-continuity of the
  filtration; dependence_inherited adds a uniform Prop 2.1 conjunct.

Export: rsz/reviews/llm_claude-auditor-bo.json.
Readings, comparisons and details: rsz/reviews/llm_claude-auditor-bo/.
