Disagreement: the author's clause name for this unit is "with adapted coefficients, on a finite
horizon [0, T]", which does not say that its solution notion (`SolvesMVFBSDEOn`) asks Z and
σ(·,Θ,P_Θ) to be progressively measurable (`IsItoIntegrand`), a condition the paper's M²
("F-adapted square integrable") does not grant. READINGS row 48 states this for the solution
predicate and points to bridges (`InM2.exists_isItoIntegrand_ae_eq`, ProgressiveSolution), so the
author knows it; but read on its own the clause is narrower than Lemma A.3, and its sibling
`a_prior_time_error_adapted_paper` (with `PaperSolution`) is the one that states the lemma in the
paper's setting. I keep the verdict narrower; the clause name should say "progressive solution".

Notes common to the Section 4 `_paper` clauses, after reading the author's account and
audit/READINGS.md:
- My RC1 said the quantities are finite in the paper's setting. READINGS row 60 is right that
  `InM2` gives no finiteness of E|X_t|² at each t; this does not change my verdict (an infinite
  right side makes a bound trivial, as in the paper).
- READINGS row 11 notes that `PaperSolution.σ_mem` evaluates σ along the solution at every time,
  including a null set of times where P_{Θ_s} may leave P_2 and the generator is unconstrained.
  I missed this. I agree it is harmless for these statements: the generator is universally
  quantified, and a paper generator extended by 0 off P_2 makes the paper's solution satisfy
  `σ_mem` (the bad times form a dt-null set). The weakening to an a.e. condition announced there
  would remove the question.
