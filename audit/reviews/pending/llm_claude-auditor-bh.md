# Reviews by llm:claude-auditor-bh (Section 4 results and Lemma A.3, adapted coefficients)

A model reviewer, of unknown family (the same-family rule applies). Readings, comparisons and
disagreements are under `llm_claude-auditor-bh/` (`*-reading.md`, `cmp/`, `dis/`); the shared
readings by paper statement are in `llm_claude-auditor-bh/shared/`.

| Unit (spec:MVFBSDE.PaperSpec.) | Verdict | Decisive reason |
|---|---|---|
| time_error_adapted | narrower | Prop. 4.1 matched; setting needs a Brownian motion on all times |
| time_error_adapted_on | faithful to the correction | Prop. 4.1 term by term, adapted coefficients, paper's setting |
| efficient_T_adapted | narrower | (4.efficient_T) with err matched; all-times setting |
| efficient_T_adapted_on | faithful to the correction | (4.efficient_T) as printed with err |
| reliable_T_errGrid_adapted | narrower | err_pi version of (4.reliable_T) matched; all-times setting |
| reliable_T_errGrid_adapted_on | faithful to the correction | printed (4.reliable_T) false with err; err_pi version is the theorem's own |
| a_posterior_conts_adapted | narrower | three true bounds of Thm 4.2; all-times setting |
| a_posterior_conts_adapted_on | faithful to the correction | Thm 4.2 with the false bound replaced by its err_pi version |
| a_posterior_conts_errGrid_adapted | narrower | 'Moreover' (a), (b) matched; all-times setting |
| a_posterior_conts_errGrid_adapted_on | faithful to the correction | 'Moreover' (a), (b) |
| deep_bsde_adapted | narrower | Cor. 4.3 matched; all-times setting |
| deep_bsde_adapted_on | faithful to the correction | Cor. 4.3, classes per N, measurable, linear growth |
| rmk43_euler_adapted | narrower | Remark 4.3 Euler display matched; all-times setting |
| rmk43_euler_adapted_on | faithful to the correction | C uniform in N >= 1, c, u |
| rmk43_loss_adapted | narrower | Remark 4.3 infimum display matched; all-times setting |
| rmk43_loss_adapted_on | faithful to the correction | equality and bound of infima as printed |
| time_error_constant_dependence_adapted | narrower | Remark 3.1 reading matched; all-times setting |
| time_error_constant_dependence_adapted_on | faithful to the correction | C a function of T, alpha, beta, L, the three norms only, before the dimensions; N_0 per instance |
| a_posterior_conts_constant_dependence_adapted | narrower | as above, Thm 4.2 corrected; all-times setting |
| a_posterior_conts_constant_dependence_adapted_on | faithful to the correction | as above |
| deep_bsde_constant_dependence_adapted | narrower | as above, Cor. 4.3; all-times setting |
| deep_bsde_constant_dependence_adapted_on | faithful to the correction | as above |
| a_prior_time_error_adapted | narrower | Lemma A.3 term by term (C also independent of d: broader there); all-times setting, no finite-horizon clause |
| rmkR_vanishing_on | faithful | R_pi -> 0, (H.2) read as standing from l.2415 |
| rmkR_rate_decoupling_on | faithful | decoupling fields, uniform 1/2-Hölder (real exponent) and Lipschitz constants; R_pi <= C tau_N |

Counts: narrower 12, faithful to the correction 11, faithful 2.

## Settings, unit by unit
- `_adapted` units: `BrownianSetting` requires a Brownian motion defined for all t >= 0 on the given
  space, with F_0 independent of the whole path. The paper has W on [0,T] only. Narrower by that
  requirement. The filtration (augmented, right-continuous) equals the paper's on [0,T].
- `_on` units: `BrownianSettingOn` is the paper's setting (W on [0,T], independent coordinates, F_0
  independent, filtration the null-set augmentation of F_0 v sigma(W_s, s <= t ^ T)).
- Solution class in both: X, Y adapted, jointly measurable, E int |.|^2 finite; Z and
  sigma(Theta) progressive with E int finite. These are what the paper's "M^2" plus an Ito integral
  require, so the class does not narrow the statements; and every solution in the class is covered
  (the paper speaks of the unique one).
- Coefficient adaptedness: the owner's convention; the printed (H.1) does not state it.

## Problems
All twelve `narrower` units have the same discrepancy, the all-times Brownian setting:
time_error_adapted, efficient_T_adapted, reliable_T_errGrid_adapted, a_posterior_conts_adapted,
a_posterior_conts_errGrid_adapted, deep_bsde_adapted, rmk43_euler_adapted, rmk43_loss_adapted,
time_error_constant_dependence_adapted, a_posterior_conts_constant_dependence_adapted,
deep_bsde_constant_dependence_adapted, a_prior_time_error_adapted.
- Exact discrepancy: the Lean requires W to extend to all times on the same space with F_0
  independent of the extension; a paper instance on a space with only a Brownian motion on [0,T]
  is excluded. `audit/READINGS.md` row 44 calls this a representation choice; it is not, since row
  44 itself notes that (H.1)(1) does not transfer to the product extension.
- Fix: for eleven of them the `_on` clause already states the claim in the paper's setting
  (I judged each faithful to the correction). The clause names of the `_adapted` clauses should
  name the restriction. For Lemma A.3 there is no `_on` clause: the paper's Lemma A.3 in its own
  setting is not stated. Adding `a_prior_time_error_adapted_on` would fix it.
- Also: the printed (4.reliable_T) with err is false (I found the endpoint counterexample before
  seeing the author's account, which gives the same reason); the corrected units use err_pi, the
  theorem's own 'Moreover' version.
- `audit/READINGS.md` row 44 is out of date: it says the finite-horizon statements are not
  inventory clauses and have no witness, and that Remark 4.1 is not restated on [0, T].
