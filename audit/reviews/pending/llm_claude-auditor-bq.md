# Review report: llm:claude-auditor-bq

Independent reviews through `machinechecked review` (reading locked before the Lean was shown).
The reviewer is an AI model of the statements' author's family (`--same-family yes`); an
accepted report would not be a human review. Export: `rsz/reviews/llm_claude-auditor-bq.json`.

Skipped: `spec:MVFBSDE.PaperSpec.linear_existence` is not in the open list (the open list has
`spec:MVFBSDE.PaperSpec.linear_existence_literal`, a different unit, not assigned).

| Unit | Verdict | Coverage | Decisive reason |
|---|---|---|---|
| moc_bwd_imp_original_adapted | mismatched | changed | Conjoins a uniform grid-form Prop 2.1 estimate (not printed in Prop 2.4); the threshold premise is the grid-form, all-drivers estimate with that fixed C, stronger than "N_0 of the printed Prop 2.1" |
| stab_exp_dependence_adapted | broader | full | Grid space and every grid driver, C uniform over d, spaces, generators with given constants; Remark 3.1's dependence through norms only not stated |
| rmk22_LQ_some | faithful with representation choices | partial | Hedged existential: the paper's LQ MFG (5.1) satisfies (H.1) for some parameters; control half not covered |
| rmk22_LQ_mfg_corrected | broader | partial | Section 5.1 claim with the needed correction c_g > 0 (shown necessary); implies the remark's MFG half and states more |
| rmk22_LQ_control_corrected | mismatched | related | Valid refutation of Section 5.2's "beta = 0 satisfies (H.1)" for every G; not a statement or refutation of the hedged Remark 2.2 |
| rmk42_rhs_vanishing | faithful with representation choices | partial | C(omegabar(T/N)^2 + R_pi) -> 0 for the solution of (1.1); rate and heuristic not stated |
| rmk42_modulus_vanishing | faithful | partial | omegabar(T/N) -> 0 from (H.2) |

Counts: faithful 1; faithful with representation choices 2; broader 2; mismatched 2.

## Problems

- **moc_bwd_imp_original_adapted (mismatched).** (A) The statement concludes
  `UniformStabilityAdapted … C` as a conjunct: Proposition 2.1 in grid form with Remark 3.1's
  uniformity; Proposition 2.4 does not print it. (B) "N_0 the natural number in Proposition 2.1"
  is the premise `StabilityFromAdapted P 𝓕 T gen G β₁ β₂ N₀ C`: the grid space, every grid driver,
  and the fixed C of (A), rather than the printed literal-space Proposition 2.1 with W fixed and
  its own C. Solution space (literal, [0,T]), one grid and its driver, the hypothesis (existence
  and uniqueness for all grid sources, xi_0 fixed), the conclusion and c_0's dependence (after
  the constants only, before d, space, generator, N, W, lambda_0) match. Fix: either name (A) as
  an addition in the clause's account and accept "broader" (READINGS row 79 says the literal
  Prop 2.1 is refuted in the project, so the grid form is the only referent for N_0), or move
  (A) out (say as a hypothesis-free companion) and state the threshold as in row 37. Vacuity:
  the solvability hypothesis can fail in the printed space (Brownian filtrations). The author
  says no setting is known where it holds, while READINGS row 22 says existence transfers to
  the literal space on cell-constant filtrations. If the hypothesis is unsatisfiable everywhere,
  the proof establishes nothing; this needs settling. It does not affect faithfulness to the
  print.
- **stab_exp_dependence_adapted (broader).** Broader by design (grid space, all drivers,
  uniformity); also Remark 3.1's dependence only through the spectral norms (and not
  explicitly on m, n) is not stated, and N_0 may depend on the generator. Fix: none needed for
  Prop 2.1; a separate clause would state Remark 3.1's norm-only dependence.
- **rmk22_LQ_mfg_corrected (broader).** A faithful correction of Section 5.1's sentence
  (c_g > 0 added, necessity proved), filed under Remark 2.2. It covers the remark's MFG half
  only; (H.2) of Section 5.1 is not stated. Fix: none, but report it as a statement about
  Section 5.1.
- **rmk22_LQ_control_corrected (mismatched, related).** Correct and strong (no G works). It
  refutes Section 5.2's sentence, not Remark 2.2, which is hedged. Fix: do not report it as a
  refutation of Remark 2.2; attach it to the Section 5.2 sentence if the inventory has it.

## Notes

- Brownian-setting vacuity: rmk22_LQ_some and the refutation rmk22_LQ_control_corrected
  quantify over `BrownianSetting` (library definition). Their force needs a setting to exist.
  The author lists witnesses for clauses 2 and 3, which I did not inspect.
- Remark 4.2 asserts more than its two units state: the first-order rate "under suitable
  structural conditions" (too vague to state as printed) and the heuristic conclusion that the
  estimator measures accuracy for small step sizes.
- Remark 2.2 in itself (control problems, the concavity mechanism, the G sentence) is stated by
  no unit beyond the existential MFG instance.
