# Reviews by llm:claude-auditor-bf (Section 2 with adapted coefficients, Lemma A.2)

The reviewer is an AI model of the author's family; any acceptance needs `--accept-same-family`
and is not a human review. Readings, comparisons and disagreements are in
`llm_claude-auditor-bf/`.

| Unit | Verdict | Decisive reason |
|---|---|---|
| spec:MVFBSDE.PaperSpec.stab_exp_adapted | broader (full) | Prop 2.1 with drift term read lambda_0(b - b-bar) + phi - phi-bar, both generators adapted; extras: grid-only martingale conditions, N_0 and C uniform in the driving martingale. |
| spec:MVFBSDE.PaperSpec.stab_exp_dependence_adapted | broader (full) | As above, plus C fixed before d, the space and the generator: more than Prop 2.1 prints; the dependence is the paper's (proof of Prop 2.4, Remark 3.1). |
| spec:MVFBSDE.PaperSpec.uniqueness_bwd_imp_adapted | broader (full) | Cor 2.2 in the larger grid space, uniform in W; no Z_N, as intended. |
| spec:MVFBSDE.PaperSpec.lemma_stab_a_priori_exp_adapted_uniform | broader (full) | Lemma A.2 term by term; C depends only on (n, m,) G, beta_1, beta_2, L as printed; grid space and any driver. |
| spec:MVFBSDE.PaperSpec.wp_bwd_imp_adapted | mismatched (changed) | Existence and uniqueness in the grid space: neither stronger nor weaker than Definition 2.1's space; the literal printed theorem is false in general. |
| spec:MVFBSDE.PaperSpec.moc_bwd_imp_adapted | mismatched (changed) | Grid space (as above); also fresh N_0 and c_0 after N, W, lam_0 (drops the tie and the dependence). |
| spec:MVFBSDE.PaperSpec.moc_bwd_imp_dependence_adapted | mismatched (changed) | Grid space; c_0's dependence as printed; N_0 fresh, after c_0. |
| spec:MVFBSDE.PaperSpec.moc_bwd_imp_inherited_adapted | mismatched (changed) | Grid space; N_0 any witness of Prop 2.1 (strongest reading); c_0's dependence dropped. |
| spec:MVFBSDE.PaperSpec.moc_bwd_imp_dependence_inherited_adapted | mismatched (changed) | Grid space only; otherwise the closest rendering (tied N_0 with Prop 2.1's uniform C, c_0 depending only on the constants), plus an extra conjunct (Prop 2.1 with uniform C). |

Counts: broader 4, mismatched 5.

## Problems

- **Solution space (all five mismatched units).** `InSN` and `IsDrivingMartingale` impose the
  martingale and strong-orthogonality conditions only for the grid sigma-algebras; Definition 2.1
  imposes them on [0, T] for the full filtration. For existence-and-uniqueness statements
  (Thm 2.5; Prop 2.4's hypothesis and conclusion) neither version implies the other. The literal
  version of Theorem 2.5 is false (W Brownian, an independent zeta revealed at a time s with s/T
  irrational, g = x + zeta, linear monotone generator: no solution in the literal S_N for any N);
  the author's ledger agrees and refutes the literal clause separately. Fix: declare the grid
  reading as a correction (non-empty reason; the grid clause should not be named "as printed"),
  and for Prop 2.4 add a literal clause or note (its literal hypothesis fails in such filtrations,
  so the literal proposition is vacuous there). With that declared, moc_bwd_imp_dependence_inherited_adapted
  and wp_bwd_imp_adapted would have no further discrepancy I found.
- **moc_bwd_imp_adapted**: also weaker than printed (fresh N_0, c_0 after N, W, lam_0); fine as an
  under-claim if named as one.
- **moc_bwd_imp_dependence_adapted**: N_0 not tied to Prop 2.1.
- **moc_bwd_imp_inherited_adapted**: dependence of c_0 dropped.

## Answers to the orchestrator's questions

- Solution space: grid-only (narrower conditions, larger space). Universal claims become broader;
  existence claims narrower; existence-and-uniqueness neither.
- Driving martingale: one per grid, quantified after N, after N_0 and the constants (uniform in
  W); more than printed (the paper fixes the family), supported by the proofs.
- Generators adapted in the estimate: both (Prop 2.1, Lemma A.2), as the proof's E[Phi_i] = 0 needs.
- Drift parenthesis: the Lean uses lambda_0(b - b-bar) + phi - phi-bar (reading A). The journal's
  literal lambda_0(b - b-bar + phi - phi-bar) is false (lambda_0 = 0, phi != phi-bar).
- N_0 of Prop 2.4: plain and dependence units: fresh; inherited: any witness of Prop 2.1 with any
  C; dependence_inherited: any threshold from which Prop 2.1 holds with the uniform C.
- Constants: C (Prop 2.1 dependence unit) and c_0 (dependence units) before d, space and generator
  - more than Prop 2.1 prints, what Prop 2.4 and Lemma A.2 print. Note: once Prop 2.4's
  conclusion holds it holds for every c_0 in (0,1) (continuation iterates), so the dependence clause
  has little logical content.
- Vacuity: none; the hypotheses hold together (linear monotone example).
