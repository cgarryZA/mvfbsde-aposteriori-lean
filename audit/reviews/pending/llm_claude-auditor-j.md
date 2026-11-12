# Review report, reviewer llm:claude-auditor-j (an AI reviewer; not a human review)

Units: Proposition 2.4, Theorem 2.5, Remark 2.1 of arXiv v3. Protocol: read, lock, show,
decide, author, submit through `machinechecked review` in the shared review directory. Readings
and comparisons: `rsz/reviews/llm_claude-auditor-j/`. Export: `rsz/reviews/llm_claude-auditor-j.json`.

| unit | verdict | decisive reason |
|---|---|---|
| moc_bwd_imp | broader (full) | printed claim and order; hypotheses weaker (measurability per (t, law), no completeness/right-continuity, W a grid martingale); N_0 uniform over W; ∃ N_0 instead of "the N_0 of Prop 2.1" (recovered with Prop 2.1) |
| moc_bwd_imp_adapted | narrower (partial) | as-printed clause plus exactly `Generator.IsAdapted` (diff checked), not printed |
| moc_bwd_imp_dependence | broader (full) | c_0 chosen from (T, L, G, α, β_1, β_2) before d, space, generator, N, W, λ_0: the strong uniform order; rest as moc_bwd_imp |
| moc_bwd_imp_dependence_adapted | narrower (partial) | dependence clause plus exactly `Generator.IsAdapted` |
| wp_bwd_imp | broader (full) | ∃ N_0 ∀ N ≥ N_0 ∀ W, unique 4-tuple solution in S_N; N_0 uniform over W; weaker hypotheses |
| wp_bwd_imp_adapted | narrower (partial) | plus exactly `Generator.IsAdapted` |
| rmk21_no_prp | faithful with representation choices (full) | printed "i.e." claim as an existence of a counterexample; Z in R^{m×d} for the printed R^m (typo) |
| rmk21_prp_M_zero | broader (full) | PRP for 𝓕 and the generated filtration ⇒ M = 0, for every element of S_N (instance: the solution) |
| rmk21_bernoulli_prp | narrower (partial) | increments fixed to ±√τ_N per coordinate (symmetric only); printed for general d, false for d ≥ 2 under the coordinatewise reading |
| rmk21_bernoulli_prp_dim_one | narrower (partial) | corrected d = 1 statement, still symmetric only |

On Remark 2.1, each clause is a claim the remark prints: the failure of the PRP (the "i.e."
sentence), M = 0 under the PRP and the filtration condition, and the Bernoulli example
("such as"), which says such processes have the PRP. The dim-one clause is a corrected statement.

## Problems

- moc_bwd_imp_adapted, moc_bwd_imp_dependence_adapted, wp_bwd_imp_adapted: the hypothesis
  `Generator.IsAdapted 𝓕 T gen` is not printed. It is a deliberate, labelled correction (the
  as-printed siblings carry the printed sentences), so nothing on the Lean side needs fixing; it
  stays `narrower` against the passage.
- rmk21_bernoulli_prp, rmk21_bernoulli_prp_dim_one: the hypothesis that each coordinate of
  ΔW_i is ±√τ_N excludes compensated asymmetric Bernoulli(p) walks, which meet every standing
  condition and are "Bernoulli processes with independent increments". Fix: require only that
  (each coordinate of) ΔW_i take at most two values. For general d, a refutation should say it
  uses the coordinatewise reading (false for d ≥ 2) and that two-valued vector increments make
  the sentence vacuous for d ≥ 2.

## Notes for the maintainer (not problems)

- moc_bwd_imp*, wp_bwd_imp*: N_0 is chosen before W (uniform over all driving martingales on
  π_N); Prop 2.4's N_0 is a free existential rather than Prop 2.1's. Neither is listed in
  audit/READINGS.md.
- READINGS row 13 says Thm 2.5 is false without adaptedness; if so, wp_bwd_imp (as printed) is
  a false printed statement and wants a refutation beside the adapted clause. I did not check this.
- No author review was recorded for any of these units.
