# Review report: Section 4 definitions (reviewer llm:claude-auditor-n)

AI reviewer of the author's model family; "accepted" status after promotion would not be a human
review. All 17 units went read -> lock -> show -> decide -> author -> submit; export in
`llm_claude-auditor-n.json`. No author review was recorded for any of these units; the author's
account compared is audit/READINGS.md rows 53-58.

| unit | verdict | decisive reason |
|---|---|---|
| def:MVFBSDE.zBar | faithful w. repr. choices | tau_N^{-1} E[int_{Icc} Z ds given F_{t_i}], i : Fin N; Mathlib totalisation off integrability |
| def:MVFBSDE.errCont | faithful w. repr. choices | i < N, sup over closed step, X-hat_{i} (castSucc), so X-hat_N never enters, as printed; ENNReal |
| def:MVFBSDE.errGrid | faithful w. repr. choices | max over 0..N (terminal included), Z sum i < N with zBar and tau_N; ENNReal |
| def:MVFBSDE.pathRegularity | faithful w. repr. choices | as printed, with zBar; ENNReal |
| def:MVFBSDE.Trial | broader | type of all (y0, z : Fin N -> ...); paper's trials are measurable |
| def:MVFBSDE.Trial.mk | broader | constructor; judged with Trial |
| def:MVFBSDE.Trial.y₀ | faithful | projection = paper's y_0 |
| def:MVFBSDE.Trial.z | faithful | projection = paper's z_i, i < N |
| def:MVFBSDE.Trial.Admissible | narrower | measurable (Borel, source read) + linear growth; linked passage prints only measurability |
| def:MVFBSDE.Trial.Admissible.mk | narrower | constructor; judged with Admissible |
| def:MVFBSDE.trialFamily | broader | exact product, but families need not consist of measurable functions |
| def:MVFBSDE.deepState | faithful w. repr. choices | recursion as printed; law = Measure.map, coefficients on all measures (not P_2); grid W |
| def:MVFBSDE.deepX | faithful w. repr. choices | first component of deepState, i in 0..N |
| def:MVFBSDE.deepY | faithful w. repr. choices | second component, Y-hat_0 = y0(xi0) |
| def:MVFBSDE.deepZ | faithful w. repr. choices | z_i(X-hat_i), i < N only |
| def:MVFBSDE.deepTuple | faithful w. repr. choices | Tuple.ofTriple with M = 0 (S^0_N convention) |
| def:MVFBSDE.terminalLoss | faithful w. repr. choices | E|Y-hat_N - g(X-hat_N, law X-hat_N)|^2 in [0, infinity] |

Counts: faithful 2; faithful with representation choices 10; broader 3; narrower 2.

Pressed points. Filtration: none of these definitions fixes the Section 4 filtration (augmented by
W and an independent F_0, complete, right-continuous); zBar/errGrid/pathRegularity take any Mathlib
filtration indexed by R, which is correct for a definition (only F_{t_i} is used); the properties
must be hypotheses of the statements (not checked here). Time conventions at t_N: errCont and
pathRegularity range over i < N with the closed step (t_N compared with index N-1), errGrid over
0..N, deepZ and Z-hat over i < N only: all as printed. Measurability: progressive vs adapted does
not enter these bodies; zBar's Bochner integral needs joint measurability, which statements must
supply. No LevyStochCalc declaration is used by these units.

## Problems

1. def:MVFBSDE.Trial, def:MVFBSDE.Trial.mk (broader). The paper's trials are measurable functions
   (l. 3031-3033); the type has no measurability. Recovered by the subtype with Measurable y0 and
   Measurable (z i). Fix: either carry measurability in the structure, or check that every
   statement quantifying over trials (and over trialFamily) adds Trial.Admissible.
2. def:MVFBSDE.trialFamily (broader). The families Ycal, Zcal_i may contain non-measurable
   functions; the paper's are "of measurable functions". Recovered by taking them to be sets of
   measurable functions. Fix as in 1.
3. def:MVFBSDE.Trial.Admissible, def:MVFBSDE.Trial.Admissible.mk (narrower). Adds linear growth
   (exists K per function), which the linked passage RSZ:sec4:deep-bsde-loss does not print; it is
   Corollary 4.3's hypothesis. Fix: split measurability (trial notion) from linear growth
   (Cor. 4.3 hypothesis), or link/document Admissible as the formal form of Cor. 4.3's hypothesis
   so that it is judged against that passage.
