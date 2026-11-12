# Review report, reviewer llm:claude-auditor-i (an AI model of the author's family; not a
# human review). Units: Proposition 2.1, Corollary 2.2, Lemma 2.3, the sentence after (2.3).

| unit | verdict | decisive reason |
|---|---|---|
| spec:MVFBSDE.PaperSpec.stab_exp | broader | Printed claim with R1 drift term and xib_0 in R^n, but gen' is not assumed measurable; meanSq is a lower integral, so the Lean is stronger than the paper and likely false |
| spec:MVFBSDE.PaperSpec.stab_exp_adapted | narrower | Exactly stab_exp plus IsAdapted on gen and gen' (not printed); this also restores gen' measurability |
| spec:MVFBSDE.PaperSpec.stab_exp_journal | broader | Faithful to the journal's printing (lambda_0 multiplies b - b' + phi - phi'), plus the same dropped measurability of gen'; that printing is false |
| spec:MVFBSDE.PaperSpec.uniqueness_bwd_imp | faithful with representation choices | (H.1) only; exists N0, for all N >= N0, W, lambda, data: two solutions agree a.s. at every grid index (no Z_N) |
| spec:MVFBSDE.PaperSpec.uniqueness_bwd_imp_adapted | narrower | Same plus IsAdapted gen (not printed) |
| spec:MVFBSDE.PaperSpec.linear_existence | faithful with representation choices | beta's >= 0, full-rank G, xi_0 in L^2(F_0); for all N >= 1, W, sources: a solution of (2.3) at lambda = 0 in S_N |
| spec:MVFBSDE.PaperSpec.lambda_one_implies | faithful with representation choices | Existence + a.s. uniqueness of (2.3) at lambda = 1 for all data implies the same for (2.1), under the standing (H.1) |

Shared representation choices: grid-indexed processes (Z indexed by i < N), W quantified per N
after the constants (uniform in W), grid strong orthogonality, pointwise-in-t reading of M^2,
filtration not assumed complete, sectionwise measurability of the generator. For units that
depend on sub-sigma-algebras I read the source of MemL2At, GridAdaptedL2, IsGridMartingale,
IsDrivingMartingale, StronglyOrthogonal, InSN, CoeffIntegrability, Sources.Admissible and
Generator.IsAdapted: all use F_{t_i}, F_0, F_t, F_T as the paper does.

## Problems

1. **stab_exp (broader).** The second generator has only `CoeffIntegrability`; no
   `Generator.IsMeasurable T gen'`. The right side is a sum of `meanSq` = lower Lebesgue
   integrals, which for non-measurable integrands can be 0. Sketch counterexample: Omega =
   [0,1] carrying a Brownian motion, a Bernstein set A (inner measure 0, complement inner
   measure 0); linear generator b = sigma = 0, f = x, g = x, G = 1, alpha = beta2 = 1,
   beta1 = 0; gen' = gen except at one t_i (and law != delta_0): b' = b + (c/tau) 1_A,
   sigma' = sigma + (c/dW_i) 1_{A^c}. Then b' tau + sigma' dW_i = b tau + sigma dW_i + c, so the
   two solutions (same data) differ (LHS > 0) while every right-side term is 0. Fix: add
   `Generator.IsMeasurable T gen'`. (READINGS row 34 calls the non-measurable gen' harmless
   for Lemma A.2; I disagree for Prop 2.1.)
2. **stab_exp_journal (broader).** It is the journal's printing, which is false at
   lambda_0 = 0 (equal generators, data differing only in phi). The inventory lists it as a
   plain clause with no refute role and no refutation is linked; FINDINGS item 2 agrees it is
   false. Fix: make it a refuted clause, refuted with a measurable gen' (e.g. gen' = gen), and
   add IsMeasurable for gen' so the refuted proposition is the printed sentence, not a
   strengthening.
3. **stab_exp_adapted, uniqueness_bwd_imp_adapted (narrower).** Each is the printed claim plus
   exactly the unprinted adaptedness hypothesis (both generators for 2.1, one for 2.2), as
   intended. Nothing to fix beyond recording that they are narrower.
