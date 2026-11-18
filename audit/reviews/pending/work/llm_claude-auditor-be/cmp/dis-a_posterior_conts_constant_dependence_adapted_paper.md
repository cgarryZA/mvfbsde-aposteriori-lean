Disagreements: none on substance. The author's clause name ("without the bound by ERR" / "with ERR_pi") and READINGS row 53 give the same correction I found (ERR never reads the terminal values X̂_N, Ŷ_N, so the printed bound of the estimator by ERR fails). The correction's `reason` field is empty in the inventory; it would help a reader to record the reason there.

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
