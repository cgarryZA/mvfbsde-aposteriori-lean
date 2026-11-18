# Comparison: stab_exp_dependence_adapted vs Proposition 2.1, with the dependence of C

## The statement
For n, m > 0, T > 0, G, alpha, beta_1, beta_2, L: there is C > 0 such that for every d > 0, every
probability space, filtration and generator satisfying the hypotheses of stab_exp_adapted with
these constants, there is N_0 >= 1 from which `StabilityFromAdapted` (exactly the conclusion of
stab_exp_adapted: all N >= N_0, all W, lam, both solutions, second generator measurable,
(H.1)(3) coefficient part, adapted, the corrected right side) holds with C.

## Item by item
- Everything inside `StabilityFromAdapted` is as in stab_exp_adapted (see that comparison and
  the common section): drift reading (A), both generators adapted, grid solution space (S),
  uniform in W.
- Quantifiers: C is chosen after n, m, T, G, alpha, beta_1, beta_2, L and before d, the space,
  the filtration and the generator; N_0 after the generator. Proposition 2.1 prints only "there
  exist N_0 and C" after the generator; it prints no dependence. The dependence is printed
  elsewhere: the proof of Proposition 2.4 applies Proposition 2.1 with "C > 0 depending only on
  constants in (H.1)", and Remark 3.1 says (for Theorem 3.2's constant, "by examining the proofs
  of Proposition 2.1 and Theorem 3.2") that the constant depends on T, alpha, beta_1, beta_2, L
  and spectral norms of G and its one-sided inverse, not explicitly on n, m, d. The Lean's C is
  a function of (n, m, T, G, alpha, beta_1, beta_2, L): it may use G (so n, m) and alpha, as that
  list does; it may not depend on d, the space or the generator, as "depending only on the
  constants" says. So the extra uniformity is the paper's (outside the statement) and is supported
  by the proof, which I read as using only these quantities (Itô isometry, ||G||, L, the
  monotonicity constants, discrete Gronwall).
- N_0 depends on everything before it, including the generator: less uniform than the proof
  gives (K_1, K_2 depend only on constants), and exactly as uniform as printed. Fine.
- Vacuity: for constants admitting no generator the statement is trivially true for those
  constants; for the linear example of stab_exp_adapted the hypotheses hold together.

## Verdict
Broader than Proposition 2.1 as printed: it adds the dependence of C (the paper's, from the proof
of Proposition 2.4 and Remark 3.1), and carries the extras of stab_exp_adapted (grid space,
uniform W). Coverage full.
