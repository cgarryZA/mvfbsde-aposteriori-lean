# Reviews by llm:claude-auditor-bc (Section 5.1 definitions)

Reviewer is an AI model of the author's family: any acceptance is not a human review.
Workings: rsz/reviews/llm_claude-auditor-bc/ (readings def_*-reading.md, comparisons c-*.md, details d-*.md).

| Unit | Verdict | Decisive reason |
|---|---|---|
| def:MVFBSDE.lqEtaBarDen | faithful w. repr. choices (full) | term-by-term the printed denominator; C := c_x for the printed, undefined "C_x" |
| def:MVFBSDE.PaperSpec.rule57N | faithful w. repr. choices (full) | round(2√2^(j-1)); no ties occur; extended to all j : ℕ |
| def:MVFBSDE.PaperSpec.rule57K | faithful w. repr. choices (full) | max(⌈√2^(j-1)⌉, 3) = number of basis functions; extended to all j |
| def:MVFBSDE.PaperSpec.rule57Λ | faithful w. repr. choices (full) | round(2√2^(l(j-1))); Table 1 values reproduced; extended domain |
| def:MVFBSDE.PaperSpec.sampleLaw | faithful w. repr. choices (partial) | i.i.d. N(0, T/N) over (p, i, λ); fixes "fresh samples per Picard iteration", one of two readings the paper admits |
| def:MVFBSDE.PaperSpec.samples57 | faithful w. repr. choices (full) | per-level law is the paper's; independence across levels and j ∈ ℕ are the formalisation's (paper silent) |
| def:MVFBSDE.PaperSpec.IsOutput57 | faithful w. repr. choices (full) | basis on [0,2], initial guess 1/K, P iterations, both regressions and any minimiser as printed; Pc = 0 edge leaves b free |
| def:MVFBSDE.PaperSpec.lqTrueErr | faithful w. repr. choices (full) | LHS of (5.5): one max over i = 0..N of X+Y mean squares, Z sum with τ, fixed weights; Z_{t_i} := σ η(t_i) |
| def:MVFBSDE.PaperSpec.lqRefErr | faithful w. repr. choices (full) | RHS of (5.5): Euler X^MS with drift -(η x + ξ)/c_α on the same increments; E[Y_s] from the supplied Y |
| def:MVFBSDE.PaperSpec.LqRateBound | faithful w. repr. choices (full) | two-sided ENNReal bound ≤ C/N² at one N; O(·)'s quantifiers are the claim's |

## Problems

None of these units has a problem verdict. Points for the reviews of the claims that use them:
- sampleLaw fixes fresh regression samples in each Picard iteration. The paper (lines 3415-3420)
  also admits one sample set reused in every iteration. A claim stated a.s. or in expectation
  over the samples covers only the fresh reading.
- samples57: the levels are independent and j ranges over all of ℕ. A claim over j = 2..9 only
  would make an O(N^-2) statement trivial, so check that j is unbounded and that ∃C comes before ∀j.
- LqRateBound / the printed (5.5): |a+b|² - |b|² = |a|² + 2ab with a = X_{t_i} - X^MS_i = O(N^-1).
  The cross term is of order N^-1·‖X^MS - X̂^P‖, so an O(N^-2) bound with C uniform over the
  numerical solutions is doubtful as printed. The claim's review should check what C depends on.
- lqEtaBarDen: the paper prints "C = C_x" with C_x undefined. The Lean reads it as c_x.
