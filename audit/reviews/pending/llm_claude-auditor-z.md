# Review report: reviewer llm:claude-auditor-z (AI reviewer; not a human review)

Units reviewed through `machinechecked review` (reading locked before `show`), shared directory
review-s9. Readings and comparisons: `rsz/reviews/llm_claude-auditor-z/`.

| Unit | Verdict | Decisive reason |
|---|---|---|
| spec:MVFBSDE.PaperSpec.lq_decouple_nonneg_cg | narrower (coverage partial, basis direct) | Exactly the printed claim (eta, xi as printed, every solution, a.s. per t) plus the hypothesis 0 <= c_g |
| spec:MVFBSDE.PaperSpec.lq_mean_Y_nonneg_cg | narrower (partial, direct) | Exactly the printed E[Y_t] formula (C read as c_x) plus 0 <= c_g |
| spec:MVFBSDE.PaperSpec.lq_Z_nonneg_cg | narrower (partial, direct) | Exactly Z = sigma eta, dt x dP-a.e., for every solution, plus 0 <= c_g |

Measurability: after locking, the sources of `InM2` and `IsItoIntegrand` were read; their
adaptedness/progressivity is for the paper's (augmented Brownian) filtration.

## Problems

All three units: the only discrepancy is the added hypothesis 0 <= c_g, which the printed
sentences do not state. As the corrected clauses they were meant to be, they are what was
intended: nothing else differs from the printed claim, and the hypotheses are satisfiable (the
witness gives a solution for some admissible parameters).
- Justification in the paper: implicit only, from the sentence that (5.1) satisfies (H.1) with
  alpha = c_g, and (H.1)(1) requires alpha >= 0 (experiments use c_g = 0.3).
- Strength: sufficient, not necessary. eta's denominator stays positive for
  c_g >= -sqrt(c_x c_alpha), etabar's negative for c_g >= c_alpha delta^-; the clauses
  under-claim on that band of negative c_g. Fix (optional): weaken to these bounds, or
  document the band where the correction says why it adds 0 <= c_g.
