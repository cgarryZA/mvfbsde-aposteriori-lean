# Reviews by llm:claude-auditor-bj (AI reviewer of the author's model family; not a human review)

| Unit | Verdict | Decisive reason |
|---|---|---|
| spec:MVFBSDE.PaperSpec.stab_exp_literal | refutation not valid | fair readings (drift (A), driver family before constants, whole-interval S_N); drops complete space / complete right-continuous filtration |
| spec:MVFBSDE.PaperSpec.stab_exp_single | refutation not valid | same, single driver |
| spec:MVFBSDE.PaperSpec.stab_exp_journal_literal | refutation not valid | journal printing (B) stated exactly; same standing-assumption gap |
| spec:MVFBSDE.PaperSpec.stab_exp_journal_single | refutation not valid | same, single driver |
| spec:MVFBSDE.PaperSpec.uniqueness_bwd_imp_literal | refutation not valid | fair readings; standing-assumption gap |
| spec:MVFBSDE.PaperSpec.uniqueness_bwd_imp_single | refutation not valid | same |
| spec:MVFBSDE.PaperSpec.uniqueness_bwd_imp_literal_adapted | broader (full) | implies the printed claim (drops usual conditions; sectionwise measurability) |
| spec:MVFBSDE.PaperSpec.uniqueness_bwd_imp_single_adapted | broader (partial) | covers only the single-driver reading |
| spec:MVFBSDE.PaperSpec.wp_bwd_imp_literal | refutation not valid | standing-assumption gap; whole-interval S_N is the stronger reading for the existence half |
| spec:MVFBSDE.PaperSpec.a_prior_time_error_literal | refutation not valid | C chosen before d (uniform in the Brownian dimension) |
| spec:MVFBSDE.PaperSpec.a_prior_time_error_literal_adapted | faithful with representation choices | printed dependence of C; harmless choices |

## Problems

- Seven refuted Section 2 clauses (stab_exp x4, uniqueness_bwd_imp_literal/_single,
  wp_bwd_imp_literal): the propositions quantify over every probability space and filtration,
  dropping the paper's standing completeness and right-continuity. A refutation counts against
  the printed claim only if its witness meets them (the deviations list, rows 1 and 42, says the
  same, and row 42 says it is open where the space precedes exists N_0). Fix: add the usual
  conditions as hypotheses, or state in Lean that each `*_admissible` witness meets them.
- wp_bwd_imp_literal: also, the whole-interval S_N is the stronger reading for existence (row 79's
  "weakest readings" holds only for universally quantified positions). Separately: under the
  whole-interval S_N, Theorem 2.5 fails even with adapted deterministic coefficients (Brownian
  driver and filtration force M = 0; b = -y, sigma = 1 - z, f = 0, g = 2x + sin x has no solution
  for any N). The account's line that the adapted clause "is proved" needs checking.
- stab_exp_journal_*: the journal printing is false for every coefficient class (lambda_0 = 0,
  phi-bar = phi + c); the account's line that the adapted clause "is proved" can only be about
  reading (A). Record the journal printing as false for this reason too.
- a_prior_time_error_literal: C is quantified before d; with d among the "constants of (H.1)"
  (it is fixed in (H.1)'s first line) C may depend on d. Fix: quantify d before C, or show the
  witness fails with one fixed d for every C.

Paths: readings, comparisons, details and disagreements under
review-s10/rsz/reviews/llm_claude-auditor-bj/; export review-s10/rsz/reviews/llm_claude-auditor-bj.json.
