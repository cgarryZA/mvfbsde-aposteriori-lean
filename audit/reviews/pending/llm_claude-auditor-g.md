# Review report: reviewer llm:claude-auditor-g (Section 3, 15 units)

Independent review through `machinechecked review` (reading locked before the Lean was shown).
The reviewer is an AI model of the author's family: an "accepted" report here is not a human
review. Export: `llm_claude-auditor-g.json` (15 reports).

| Unit | Verdict | Decisive reason |
|---|---|---|
| def:MVFBSDE.errorSq | faithful with representation choices | Term-by-term the left side of Thms 3.1/3.2; values in [0, inf] |
| def:MVFBSDE.specNorm | faithful | Operator norm between Euclidean spaces = largest singular value |
| def:MVFBSDE.introEstimator | faithful with representation choices | (1.2) on a general grid; ENNReal, Measure.map law |
| spec:...error_efficient_discrete_exp | faithful with representation choices | (H.1)(2) only (+ preamble measurability); C = C(T, L) chosen before everything else |
| spec:...error_efficient_discrete_exp_adapted | narrower | As printed plus exactly Generator.IsAdapted |
| spec:...error_reliable_discrete_exp | faithful with representation choices | (H.1); exists C, N0 after the data; every solution; C uniform in the grid-dependent W |
| spec:...error_reliable_discrete_exp_adapted | narrower | As printed plus exactly Generator.IsAdapted |
| spec:...constant_dependence | faithful with representation choices (coverage partial) | C a function of T, alpha, beta1, beta2, L and the three norms, before dimensions; N0 per setting; last sentence of the remark not covered |
| spec:...constant_dependence_adapted | narrower | As printed plus exactly Generator.IsAdapted |
| spec:...estimator_equivalent_to_error | broader | No threshold N0: asserts reliability for every N >= 1 |
| spec:...estimator_equivalent_to_error_adapted | narrower | Paper + IsAdapted; but differs from the as-printed clause also by N0 |
| spec:...auxiliary_inSN | faithful with representation choices | (3.2) by Fin.induction; S_N membership under (H.1) |
| spec:...auxiliary_inSN_adapted | narrower | As printed plus exactly Generator.IsAdapted |
| spec:...error_law_Theta_bar_bwd_imp | faithful with representation choices | Identity (3.3) with E supplied in the last term (printed without E) |
| spec:...estimator_reduces_to_intro | faithful | (3.1) at M = 0 equals (1.2) on gridTime |

For measurability-sensitive definitions (MemL2At, GridAdaptedL2, IsGridMartingale,
IsDrivingMartingale, Generator.IsMeasurable, Generator.IsAdapted, CoeffIntegrability) I read the
declaration's own source after locking: the sigma-algebras are F_{t_i} (grid), F_t x Borel
(IsAdapted for b, sigma, f), F_T x Borel (g), m0 for IsMeasurable: the paper's.

## Problems

- **estimator_equivalent_to_error (broader).** The prose sentence is the consequence of Thms 3.1
  and 3.2; reliability holds only for sufficiently large N. The Lean asserts both inequalities for
  all N >= 1 (no N0), so it claims more than the paper and is not "their conjunction" (the
  author's scope note). If this clause were refuted at small N, that would refute a straw man.
  Fix: `∃ N₀, ∀ N ≥ N₀` after the constant, as in the adapted clause.
- **estimator_equivalent_to_error_adapted (narrower).** Narrower by IsAdapted (intended), but it
  is not "the as-printed clause plus exactly adaptedness": it also adds N0. Fixed by the fix above.
- **The four other _adapted clauses (narrower).** Each is the printed claim plus exactly
  `Generator.IsAdapted 𝓕 T gen`, nothing else. Narrower is the intended status of a correction;
  IsAdapted asks for (F_t x Borel)-measurability at every t in [0,T] and also for g, a little
  more than the proofs of Thms 3.1/3.2 use, but it is the natural condition.
- **error_law_Theta_bar_bwd_imp (note, not a problem verdict).** The printed (3.3) has no E in its
  last term; the "as printed" clause supplies it without saying so. Record it as a typo correction
  in READINGS / the docstring.
