# Review report, reviewer llm:claude-auditor-bg

Reviewer is an AI model of the author's family: "accepted" here is not a human review.
Readings, comparisons and disagreements: rsz/reviews/llm_claude-auditor-bg/.

| unit | verdict | decisive reason |
|---|---|---|
| spec:MVFBSDE.PaperSpec.error_efficient_discrete_exp_adapted | faithful to the correction | Thm 3.1 with C after T, L only, every N >= 1, every solution; only adaptedness added |
| spec:MVFBSDE.PaperSpec.error_reliable_discrete_exp_adapted | faithful to the correction | Thm 3.2: full (H.1), exists C, N_0 after the data, every N >= N_0, approximation, solution |
| spec:MVFBSDE.PaperSpec.estimator_equivalent_to_error_adapted | faithful to the correction | two-sided bound with one C and the threshold of Thm 3.2 |
| spec:MVFBSDE.PaperSpec.auxiliary_inSN_adapted | faithful to the correction | (3.3) by induction; conclusion is membership in S_N |
| spec:MVFBSDE.PaperSpec.constant_dependence_adapted | faithful to the correction (partial) | C a function of T, alpha, beta_1, beta_2, L and the three norms, each norm in its printed case; N_0 free; last sentence not covered |
| spec:MVFBSDE.PaperSpec.nonuniform_error_efficient_adapted | faithful to the correction (partial) | Thm 3.1 on every partition, C(T, L) |
| spec:MVFBSDE.PaperSpec.nonuniform_error_reliable_adapted | faithful to the correction (partial) | Thm 3.2 with a mesh bound delta, C and delta uniform over partitions |
| spec:MVFBSDE.PaperSpec.nonuniform_error_efficient | faithful (partial) | printed hypotheses, C(T, L) before everything: the printed claim as refutation target |
| spec:MVFBSDE.PaperSpec.nonuniform_error_reliable | faithful (partial); judgement changed after step 3 to refutation not valid | W quantified after C and delta |

## Problems

- spec:MVFBSDE.PaperSpec.nonuniform_error_reliable (refuted, printed clause 3 of the
  footnote). The driver W is quantified after C and delta, so the refuted proposition
  needs C and delta to hold uniformly over all drivers on each partition. The printed
  setting gives the driver as part of the data (l. 865-873), before the constants, and
  READINGS row 78 reads it the same way. So refuting this proposition refutes the printed
  claim only if the counterexample's driver depends on the partition alone, and the
  recorded scope does not say whether it does. Fix: give a clause with the driver family
  pi -> W^pi fixed before C and delta (like the uniform `_literal` clauses), or record in
  the scope that the driver is a function of the partition. Blind verdict: faithful.
  Revised verdict: refutation not valid. Promotion will not promote this report.

## Notes (not problems)

- Representation choices shared by all units (in each comparison): grid-indexed processes;
  [0, infinity]-valued expectations; a general filtration; measurability per (t, mu);
  adaptedness as F_t (x) Borel joint measurability (I locked a per-theta reading, which is
  equivalent on the paper's instances after a null-set modification); W per grid with
  constants uniform over W (stronger, so harmless for the proved clauses); (H.1)(3) read
  pointwise in t (READINGS row 18 says this is a substantive interpretation).
- READINGS row 77 says only the adapted nonuniform forms are stated. Clauses 1 and 3
  (printed, refuted) exist too, so that row is out of date.
- The printed (non-adapted) efficiency estimate seems to fail only through cross terms
  sum_j delta sigma_j dW_j that are not orthogonal, giving a constant that grows with N.
  This is consistent with the "outside the standing assumptions" scope. I did not check
  the refutation.
