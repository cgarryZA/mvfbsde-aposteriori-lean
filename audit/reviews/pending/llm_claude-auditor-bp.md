# Reviews by llm:claude-auditor-bp (definition units)

Reviewer: an AI model of the author's family; a report is not a human review.

| Unit | Verdict | Decisive reason |
|---|---|---|
| def:MVFBSDE.introEstimator | faithful with representation choices | four terms, index ranges, general Delta_j, joint laws, max outside E, no martingale term, all as (1.2); ENNReal lintegrals |
| def:MVFBSDE.PaperSpec.LiteralUniquelySolvable | faithful with representation choices | existence + a.s. uniqueness at grid times in the printed S_N (continuous-time martingale conditions), for all grid-L^2 sources, xi_0 fixed |
| def:MVFBSDE.SolvesMVFBSDEOn | faithful with representation choices | (1.1) for each t a.s., M^2 X, Y, progressive Z and sigma(...), pathwise-integrable b, f, Ito integrals row by row, pointwise joint laws, Section 4 setting |
| def:MVFBSDE.PaperSolutionAE | faithful with representation choices | as above with Z only in M^2 and sigma(...) a.e. equal to an M^2 process; equations still at every t |
| def:MVFBSDE.Bridges.BrownianSettingOn | faithful with representation choices | d independent BMs on [0,T], F_0 independent, filtration = augmentation of F_0 v sigma(W_s, s<=t) (`aug` taken by name) |
| def:MVFBSDE.PaperSpec.StabilityFromAdapted | broader | Prop 2.1's estimate, but uniform over all grid driving martingales and grid-S_N solutions; second generator adapted+measurable; drift read lam(b-b')+(phi-phi') |
| def:MVFBSDE.PaperSpec.UniformStabilityAdapted | broader | C fixed before d, space, filtration, generator: Prop 2.1 plus Remark 3.1's dependence claim |

## Problems

- **StabilityFromAdapted (broader).** It quantifies over every grid driving martingale (the paper fixes W)
  and over solutions in the grid space; the second generator must be adapted and measurable (printed:
  only (H.1)(3); adaptedness is the standing convention); the drift term is lam(b - b') + phi - phi', which
  is not the journal's literal lam(b - b' + phi - phi') and resolves arXiv's unbalanced parenthesis. Fix:
  say so in the docstring; any statement that uses it as a hypothesis assumes more than the paper (the
  ledger says Prop 2.4 avoids this with its own existential N0).
- **UniformStabilityAdapted (broader).** "exists C, UniformStabilityAdapted C" asserts that one C serves
  every dimension d, probability space, filtration and generator with given (T, G, alpha, beta's, L): this
  is Remark 3.1 / Prop 2.4's dependence claim, stronger than Prop 2.1 as printed. Fix: label the clause
  that uses it as carrying Remark 3.1's claim (or keep a per-setting clause beside it).
- Not a verdict problem, but unchecked: `LevyStochCalc.Probability.aug` and `SimplePredictable` are
  external and `review show` did not expand them; three verdicts rely on their names.

Export: rsz/reviews/llm_claude-auditor-bp.json. Readings, comparisons, details: rsz/reviews/llm_claude-auditor-bp/.
