# Reviews by llm:claude-auditor-bn (Section 4 results and Lemma A.3, adapted coefficients)

Reviewer: an AI model of the statements' author's family (`--same-family yes`); these are not
human reviews. Workflow: all 13 readings locked before any `show`; verdicts recorded before the
author's accounts. Readings, comparisons and disagreements are in
`llm_claude-auditor-bn/` (`*-reading.md`, `*-comparison.md`, `cmp/*.detail.md`, `dis/`).

| Unit (spec:MVFBSDE.PaperSpec.…) | Verdict | Decisive reason |
|---|---|---|
| time_error_adapted_paperAE | broader (full) | Prop. 4.1 as printed; the discrete solution ranges over the grid S_N, which contains the paper's solution |
| a_posterior_conts_adapted_paperAE | narrower (partial) | three of Thm 4.2's four inequalities; (4.reliable_T) with ERR is omitted, and it is false as printed |
| efficient_T_adapted_paperAE | faithful w. repr. choices (full) | (4.efficient_T) with ERR as printed; grid values for S^0_N, values in [0, inf] |
| reliable_T_errGrid_adapted_paperAE | faithful to the correction (partial) | (4.reliable_T) with ERR_pi (the paper's own "Moreover" form); the ERR form is false as printed |
| a_posterior_conts_errGrid_adapted_paperAE | faithful w. repr. choices (full) | both estimates with ERR_pi, as the "Moreover" sentence says |
| deep_bsde_adapted_paperAE | broader (full) | Cor. 4.3 as printed, C after the trial class as printed; the family Y may depend on N |
| rmk43_loss_adapted_paperAE | faithful w. repr. choices (full) | Remark 4.3's display: equality of infima and the bound, infima in [0, inf] |
| rmkR_vanishing_paperAE | faithful w. repr. choices (full) | R_pi -> 0 for the solution; (H.2) assumed, which is standing at that place |
| rmkR_rate_decoupling_paperAE | faithful w. repr. choices (full) | decoupling fields with uniform 1/2-Hölder (real exponent) and Lipschitz constants give R_pi <= C tau_N |
| time_error_constant_dependence_adapted_paperAE | broader (full) | C depends only on T, alpha, beta's, L and the three spectral norms; N_0 on everything; grid S_N |
| a_posterior_conts_constant_dependence_adapted_paperAE | narrower (partial) | dependence as printed for the three true inequalities; the ERR reliability bound is omitted (false as printed) |
| deep_bsde_constant_dependence_adapted_paperAE | broader (full) | C before dims and trial classes, depending only on the listed constants; Y may depend on N |
| a_prior_time_error_adapted_paperAE | broader (full) | Lemma A.3 term by term, C after eps and the (H.1) constants, uniform in N, d, the modulus, the solution |

Counts: faithful with representation choices 5; broader 5; faithful to the correction 1;
narrower 2.

Hypotheses checked for every unit: no hypothesis on the solution, the Brownian motion or the
space beyond the paper's. (H.1)(3) is read pointwise in t in the Lean; that is not implied by the
printed M^2 condition alone but is implied together with (H.2), which every unit assumes. The
measurability of sigma with the W_2-Borel sigma-algebra is the printed "measurable". Adaptedness
is the owner's convention. Quantities (ERR, ERR_pi, R_pi, the estimator, Zbar) match the
printed formulas, including ERR's closed subintervals and its omission of the endpoint values,
and ERR_pi's inclusion of i = N.

## Problems

- **a_posterior_conts_adapted_paperAE** (narrower, partial). The printed inequality
  (4.reliable_T) with the continuous error ERR, E_pi <= C(omega_bar(tau_N)^2 + R_pi + ERR), is
  absent. It is false as printed: ERR reads only Xh_i, Yh_i for i < N, the estimator also reads
  Xh_N (forward residual at i = N-1) and Yh_N (terminal term); shifting Xh_N by a constant K
  keeps ERR fixed and makes E_pi grow like K^2, for every N, in a setting meeting all hypotheses
  (n = m = d = 1, b = sigma = 0, f = x, g = x, G = 1; X = xi_0, Y_t = (1+T-t) xi_0, Z = 0). The
  author's account gives the same reason and files the clause as a correction. Fix: none needed
  in the statement; show the printed inequality refuted beside it (the author cites one; not
  reviewed here). My "narrower" is in substance agreement with that correction.
- **a_posterior_conts_constant_dependence_adapted_paperAE** (narrower, partial). Same omission
  for Remark 3.1 applied to Theorem 4.2; same reason and the same fix.

No unit was vacuous, mismatched or narrower by an added hypothesis.
