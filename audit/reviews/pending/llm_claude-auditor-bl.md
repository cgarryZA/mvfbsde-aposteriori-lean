# Reviews by llm:claude-auditor-bl (Section 5.1 example; AI reviewer of the author's model family; not a human review)

| Unit | Verdict | Decisive reason |
|---|---|---|
| spec:MVFBSDE.PaperSpec.lq_mean_Y_defined | faithful with representation choices | Printed range (c_g free), definedness on [0,T] as conjuncts; C := c_x for the undefined "C_x". Literal sentence; false for some c_g < 0. |
| spec:MVFBSDE.PaperSpec.lq_mean_Y_nonneg_cg | narrower | Adds 0 <= c_g, not printed. |
| spec:MVFBSDE.PaperSpec.lq_mean_Y_etabar_no_pole | narrower | Adds a hypothesis equivalent to "denominator of eta-bar has no zero on [0,T]": exactly the formula's domain; broadest correct form. |
| spec:MVFBSDE.PaperSpec.lq_mean_Y_defined_H1 | narrower | Adds (H.1) for the example, equivalent to c_g > 0 and c_x > hbar^2/(4c_a); the passage does not assume it. |
| spec:MVFBSDE.PaperSpec.lq_true_error_output | narrower | (5.5) for algorithm outputs on every training realisation; paper says "a given numerical solution" of the form (5.3). |
| spec:MVFBSDE.PaperSpec.lq_true_error_output_ae | narrower | Algorithm outputs, a.e. Gaussian training sample, existential minimiser selection, one constant uniform in the sample. |
| spec:MVFBSDE.PaperSpec.lq_true_error_output_57 | narrower | Adds the experiments' rule (5.7), domain [0,2], guess 1/K, j extended past 9, a.e. sample, existential selection. |

## Findings on the paper (reviewer's analysis)
- Mean of Y: "C = C_x" is undefined; c_x is the only value that makes the formula right (eta-bar then
  solves the mean's Riccati equation). c_g is not in the positivity list. The (H.1) remark needs c_g > 0
  (alpha = c_g, beta_1 = 0, alpha + beta_1 > 0). The formula is defined for every T iff
  c_g >= hbar/2 - sqrt(hbar^2/4 + c_a c_x); otherwise it has a pole for large T. Experiments: c_g = 0.3.
- (5.5): stated, not proved; for "a given numerical solution" with the weights held fixed (E over the
  evaluation path, conditional on training samples); (5.7) comes afterwards for the experiments; the
  O(N^-2) is in N with no stated dependence of the constant. The argument through the strong order 1
  of X^MS gives a cross term O(N^-1 * own error), so O(N^-2) is doubtful unless the solution's error is
  itself O(1/N).

## Problems
Every unit except the first is narrower; each is a deliberate restriction (a corrected or scoped
clause), not a defect of transcription:
- lq_mean_Y_nonneg_cg: excludes c_g < 0, including c_g in [hbar/2 - sqrt(hbar^2/4 + c_a c_x), 0) where the
  formula is right for every T. Not a defect if read as a correction; clause 3 covers the gap.
- lq_mean_Y_etabar_no_pole: adds only the definedness of the printed formula; to be read as a correction.
- lq_mean_Y_defined_H1: (H.1) range is narrower than the printed range.
- lq_true_error_output: object restricted to algorithm outputs (another clause covers all solutions).
- lq_true_error_output_ae: restricted to outputs, a.e.; the existential choice of minimiser claims less
  than "the output", and the constant is uniform over samples (more than per realisation). Its refutation
  does not reach the per-realisation reading, which I consider closest to the paper's.
- lq_true_error_output_57: adds the experiments' choices, which (5.5) does not assume; j beyond 9 is
  an interpretation.
Common to the three (5.5) units: Z_{t_i} on the left is replaced by sigma eta_{t_i} (the paper's own
Z_t = sigma eta_t), so the Z sums coincide and the units say nothing about Z.

Export: rsz/reviews/llm_claude-auditor-bl.json
