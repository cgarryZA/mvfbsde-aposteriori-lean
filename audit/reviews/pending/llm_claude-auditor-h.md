# Review report, reviewer llm:claude-auditor-h (AI reviewer; not a human review)

Units: the coupling bound of the Introduction and Lemma A.2 (arXiv v3 numbering). Readings were
locked before `review show`; readings, comparisons and details are in
`reviews/llm_claude-auditor-h/`; export: `reviews/llm_claude-auditor-h.json`.

| Unit | Verdict | Decisive reason |
|---|---|---|
| def:MVFBSDE.StabAprioriEstimate | faithful with representation choices | Every term, coefficient, index and evaluation point of the printed inequality (sigma term included) matches; values in [0, infinity], ofReal coefficients. |
| spec:...w2_coupling_bound | faithful with representation choices | Same quantifiers and W_2 (real exponent 1/2, checked in the source); ENNReal values, any Omega : Type, n = 0 allowed. |
| spec:...lemma_stab_a_priori_exp | mismatched (changed) | EXISTS C after u, v and eps: near-vacuous. |
| spec:...lemma_stab_a_priori_exp_adapted | mismatched (changed) | Same near-vacuity, plus added adaptedness of both generators. |
| spec:...lemma_stab_a_priori_exp_uniform | broader (full) | C after G, beta1, beta2, L only, as printed; barred generator has no measurability, unbarred measurability per (t, mu). |
| spec:...lemma_stab_a_priori_exp_adapted_uniform | narrower (partial) | Adds Generator.IsAdapted for gen and gen', which the paper does not print. |

## Problems

1. **lemma_stab_a_priori_exp** (mismatched). `∃ C, 0 < C ∧ StabAprioriEstimate … C` comes
   after u, v and eps1, eps2, eps3 > 0. For u, v in S_N the LHS is finite, so whenever
   S = sum_{i<N} E[|dX_i|^2+|dY_i|^2+|dZ_i|^2] tau^2 > 0, C = LHS/S + 1 works trivially. The
   clause only says something when the two solutions agree a.s. at every index before N. The
   printed lemma fixes C before the solutions and eps, even on its weakest reading.
   Fix: put ∃ C before N (after the generator hypotheses), or before all binders as in the
   uniform clause, or drop this clause.
2. **lemma_stab_a_priori_exp_adapted** (mismatched). The same misplaced ∃ C, plus the added
   hypotheses Generator.IsAdapted F T gen and Generator.IsAdapted F T gen' (F_t ⊗ Borel, and
   F_T ⊗ Borel for g, read in the source). Fix the ∃ C position as in 1. The adaptedness is a
   deliberate correction: narrower against the passage.
3. **lemma_stab_a_priori_exp_adapted_uniform** (narrower). Excludes measurable but non-adapted
   random generators, which the printed lemma covers. Leave it as it is if it is kept as the
   corrected statement beside the printed (uniform) one. Otherwise there is nothing to fix.

Not a problem, noted: the uniform clause is "broader", not "faithful", only because gen' has no
measurability hypothesis and gen's is per (t, mu). Both make the Lean claim stronger. I read
xi0, bar xi0 in L^2(F_0; R^n): the printed R^m is a typo.
