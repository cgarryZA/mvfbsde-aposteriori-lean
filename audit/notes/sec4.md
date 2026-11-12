# Inventory digest: Section 4 (arXiv v3, lines 2355-3253)

45 entries in `sec4.json`: 10 formal, 16 proof-step, 8 definition, 2 literature, 6 expository,
3 part-of. All restatements are mine; line numbers refer to the v3 LaTeX file.

## 1. Entries

| key | number | kind | scope | one line |
|---|---|---|---|---|
| sec4:overview | - | running-text | expository | announces Thm 4.2 and a "justification for convergence" of a deep solver |
| sec4:brownian-setting | - | setting | definition | W Brownian, F = augmented filtration of W and an independent F_0, (H.1) |
| sec4:continuous-mvfbsde | (1.1) | notation | definition | the continuous MV-FBSDE (displayed at 353-367) as Sec. 4 uses it |
| sec4:existence-uniqueness | - | running-text | literature | unique solution in M^2, by PRP + "extending" BYZ 2015 Thm 2; no proof |
| assum:time_reg | (H.2) | assumption | definition | \|phi(t,.)-phi(s,.)\| <= bar_omega(\|t-s\|), uniform in space/measure |
| eq:error_T | - | definition | definition | ERR: sup over closed [t_i,t_{i+1}], i<N, vs hatX_i; hatX_N never occurs |
| eq:error_T_N | - | definition | definition | ERR_pi on grid points i in {0..N}; barZ_i = E_i int Z / tau_N |
| eq:L2_Regularity_proj | - | definition | definition | R_pi: L^2 path regularity of the exact (X,Y,Z) |
| sec4:err-estimable | - | running-text | part-of | announcement, carried by Thm 4.2 |
| rmk:R | Remark 4.1 | remark | part-of | three claims below |
| sec4:rmkR-vanishing | Remark 4.1 | running-text | formal | R_pi -> 0; printed justification incomplete |
| sec4:rmkR-rate-cited | Remark 4.1 | running-text | literature | R_pi = O(tau) if b, sigma free of Z (arXiv:2011.06664) |
| sec4:rmkR-rate-decoupling | Remark 4.1 | running-text | formal | R_pi = O(tau) given regular decoupling fields U, V |
| sec4:prop41-lead | - | running-text | expository | pointer to Appendix A.3 |
| thm:time_error | Prop. 4.1 | proposition | formal | grid error exact vs discrete (incl. E\|M^pi_N\|^2) <= C(bar_omega^2 + R_pi) |
| thm:a_posterior_conts | Thm 4.2 | theorem | formal | four inequalities (ERR / ERR_pi, two directions) |
| eq:efficient_T | Thm 4.2 | clause | formal | ERR <= C(bar_omega^2 + R_pi + E_pi); holds |
| eq:reliable_T | Thm 4.2 | clause | formal | E_pi <= C(bar_omega^2 + R_pi + ERR); **false as printed** |
| sec4:thm42-errpi | Thm 4.2 | clause | formal | both directions with ERR_pi; hold |
| sec4:thm42-step-triangle | - | proof-step | proof-step | ERR <= 2(ERR_pi + R_pi); holds |
| sec4:thm42-step-reduction | - | proof-step | proof-step | reduce to two inequalities; second target false |
| sec4:thm42-step-split | - | proof-step | proof-step | split ERR_pi via discrete solution; holds |
| sec4:thm42-step-combine | - | proof-step | proof-step | Prop 4.1 + Thm 3.2 on (hatX,hatY,hatZ,0); holds |
| sec4:thm42-step-residual-identity | - | proof-step | proof-step | residuals via integral form; holds (missing E typo) |
| sec4:thm42-step-lipschitz-g | - | proof-step | proof-step | E_pi <= C(max_{0..N} grid errors + A_i, B_i); holds |
| sec4:thm42-step-A1 | - | proof-step | proof-step | Cauchy-Schwarz + Ito isometry; needs adapted coefficients |
| sec4:thm42-step-A2 | - | proof-step | proof-step | (H.2) + Lipschitz; holds |
| sec4:thm42-step-A3 | - | proof-step | proof-step | <= C(bar_omega^2 + R_pi + ERR); holds |
| sec4:thm42-step-B1..B3 | - | proof-step | proof-step | same for the backward sum; hold |
| sec4:thm42-step-summarize | - | proof-step | proof-step | **does not follow**: i = N terms not in ERR |
| eq:err_vanishing_R | Remark 4.2 | remark | expository | estimator measures accuracy for small tau |
| sec4:deep-bsde-lead | - | running-text | expository | attribution of the deep BSDE solver |
| eq:deep_fbsde_exp | - | definition | definition | Euler scheme driven by y_0, z_i; hatZ_N undefined |
| sec4:deep-bsde-loss | - | definition | definition | trial family C = Y x prod Z_i (depends on N), terminal loss |
| sec4:cor43-lead | - | running-text | expository | "extends Thm 1 of Han-Long" |
| cor:deep_bsde | Cor. 4.3 | corollary | formal | ERR of solver output <= C(bar_omega^2 + R_pi + terminal loss) |
| sec4:cor43-step-membership | - | proof-step | proof-step | output in S_N^0; needs unstated measurability/integrability |
| sec4:cor43-step-estimator | - | proof-step | proof-step | E_pi = terminal loss; holds |
| sec4:cor43-step-apply | - | proof-step | proof-step | apply (4.efficient_T); holds |
| Remark-4.3 | Remark 4.3 | remark | part-of | three items below |
| sec4:rmk43-euler | Remark 4.3 | running-text | formal | Euler stability: solver vs discrete solution; holds (my reconstruction) |
| sec4:rmk43-loss | Remark 4.3 | running-text | formal | inf loss <= C(bar_omega^2 + R_pi + inf approx of (Y_0, barZ)); holds |
| sec4:rmk43-outlook | Remark 4.3 | running-text | expository | convergence left open |


## 2. Modelling notes

Objects a Lean formalisation of Section 4 needs (printed definition, then open choices):

- **Probability space and filtration.** Complete (Omega, F, P); d-dimensional Brownian motion W;
  F_t = augmentation of sigma(F_0, W_s : s <= t), F_0 independent of W (2373-2379). Open:
  which null sets augment; right-continuity (Section 2 requires it; unstated here); how extra
  simulation randomness used by numerical schemes enters (only via F_0).
- **Brownian increments for the discrete scheme.** Delta W_i = W_{t_{i+1}} - W_{t_i}; the Section 2
  hypothesis E_i[Delta W_i Delta W_i^*] = tau_N I_d must be derived (independence of increments
  from F_{t_i}).
- **Stochastic integrals.** int sigma(s, Theta_s, Law Theta_s) dW_s with R^{n x d}-valued
  integrand and int Z_s dW_s with R^{m x d}-valued Z: L^2 Ito integral for progressively
  measurable square-integrable matrix integrands, its isometry, and its value at grid times.
  Proof of Thm 4.2 also integrates piecewise-defined integrands hatsigma(t_j) - sigma(t).
- **Spaces of processes.** M^2(0,T; R^k) is printed as "F-adapted square integrable process".
  Choice: progressive vs adapted; norm E int |.|^2 dt vs sup_t E|.|^2; whether X, Y are continuous
  with E sup |.|^2 finite (needed for the maxima over t in ERR, R_pi to be attained and for
  Remark 4.1). S_N, S_N^0 from Definition 2.1 with this filtration; the value at t_N is free.
- **Laws and W_2.** theta -> Law(theta) into P_2(R^k) with the 2-Wasserstein distance, and
  W_2(Law U, Law V)^2 <= E|U - V|^2. Law(Z_t) at each t needs a fixed version of Z (Z is only
  dt x dP-a.e. determined).
- **Random coefficients.** b, sigma, f: Omega x [0,T] x R^n x R^m x R^{m x d} x P_2 -> ...,
  g: Omega x R^n x P_2(R^n) -> R^m. Open: adaptedness / progressive measurability in (omega, t)
  for each fixed (theta, mu) (needed; unstated); pointwise-in-t square integrability of
  b(t, 0, delta_0) (follows from (H.1)(3) only with (H.2)).
- **Solution of the continuous equation.** Integral form (1.1) for all t in [0,T]. Open: "for
  each t a.s." vs "a.s. for all t"; continuity of X, Y; uniqueness class. Existence and uniqueness
  is cited only (sec4:existence-uniqueness): take it as a hypothesis "(X, Y, Z) solves (1.1)"
  (the proofs of Prop 4.1 and Thm 4.2 use only that), and record existence as a literature entry.
- **(H.2).** bar_omega: [0, infinity] -> [0, infinity], monotone, bar_omega(0) = 0, continuous at
  0; may be +infinity (ENNReal-valued, or real-valued with a finiteness clause for large N);
  one null set for all arguments.
- **ERR, ERR_pi, R_pi, barZ_i.** Suprema over closed intervals (iSup; values possibly infinite);
  barZ_i = conditional expectation given F_{t_i} of a Bochner time integral, divided by tau_N.
  Index ranges exactly as printed: ERR and R_pi over i in {0..N-1} with t in [t_i, t_{i+1}];
  ERR_pi's X, Y maximum over i in {0..N}.
- **E_pi for triples.** eq:error_estimator_intro, equal to the general estimator with hatM = 0.
- **Deep BSDE.** Measurable y_0, z_i with linear growth; family C per N; output via the forward
  Euler recursion with exact laws; a value hatZ_N must be chosen (any adapted L^2 value).
- **"Sufficiently large N"**: one threshold N_0 for all triples, combining Theorem 2.5's,
  Theorem 3.2's, Proposition 4.1's and finiteness of bar_omega(tau_N); constants independent of
  N and of the triple, depending on the (H.1) data as in Remark 3.1 (precise list not printed for
  Section 4).

## 3. Dependency order (edges "A uses B")

- sec4:existence-uniqueness -> sec4:brownian-setting, sec4:continuous-mvfbsde, (H.1)
- thm:time_error -> (H.1), (H.2), sec4:existence-uniqueness, thm:wp_bwd_imp, eq:L2_Regularity_proj,
  eq:error_T_N, rmk:constant_dependence; proof -> lemma:a_prior_time_error, lemma:gronwall,
  thm:stab_exp (appendix)
- sec4:rmkR-vanishing -> eq:L2_Regularity_proj, sec4:existence-uniqueness
- sec4:rmkR-rate-decoupling -> eq:L2_Regularity_proj
- thm:a_posterior_conts -> thm:time_error, thm:error_reliable_discrete_exp, thm:wp_bwd_imp,
  eq:error_T, eq:error_T_N, eq:L2_Regularity_proj, eq:error_estimator_intro, eq:error_law_exp,
  (H.1), (H.2)
- eq:efficient_T -> steps triangle, split, combine; sec4:thm42-errpi -> combine, A3 (corrected)
- eq:reliable_T -> residual-identity, lipschitz-g, A1-A3, B1-B3, summarize
- cor:deep_bsde -> eq:efficient_T, eq:deep_fbsde_exp, sec4:deep-bsde-loss
- sec4:rmk43-euler -> eq:deep_fbsde_exp, eq:MV-fbsde_exp, lemma:gronwall, (H.1)(2)
- sec4:rmk43-loss -> sec4:rmk43-euler, thm:error_efficient_discrete_exp, thm:time_error
- eq:err_vanishing_R -> (H.2), Remark 4.1, thm:a_posterior_conts

## 4. Risks

1. **Theorem 4.2, (4.reliable_T) with ERR is false as printed.** ERR never contains hatX_N,
   hatY_N (at t = T it compares X_T with hatX_{N-1}), but E_pi does (forward residual at
   i = N-1, terminal term, backward residual at i = N-1). Shifting hatX_N by a deterministic K
   leaves ERR, R_pi, bar_omega unchanged and sends E_pi to infinity. The proof's last step
   (2996-2997) silently bounds max over i in {0..N} of E|delta X_i|^2 by ERR. The ERR_pi version
   holds by a corrected route. Per the rules: state the printed clause, refute it, and state the
   ERR_pi version (and, if wanted, a variant of ERR including i = N) beside it. It remains to decide whether a reading with hatX_t at t = t_{i+1} counts as an alternative reading;
   the printed formula does not support it.
2. **Label swap.** The display labelled `efficient_T` is the reliability direction and
   `reliable_T` the efficiency direction (relative to Theorems 3.1/3.2 and 1620-1630). Name Lean
   declarations by content, not label.
3. **Cited existence/uniqueness of the continuous solution** is an asserted extension of a
   published theorem (random xi_0; random coefficients unclear), with no proof. Everything in
   Section 4 rests on it. Formalise statements over any solution.
4. **Unstated measurability/integrability of random coefficients**: adaptedness for each
   fixed argument (needed for Ito isometry in Thm 4.2 and for Cor 4.3's membership in S_N^0) and
   grid-time square integrability (from (H.1)(3) + (H.2)). Also unstated right-continuity of the
   filtration when Section 2-3 results are applied.
5. **Remark 4.1** "R_pi -> 0 by M^2 + dominated convergence" is true but its justification omits
   path continuity / L^2-continuity of X, Y and the density argument for Z.
6. **Overclaim in the section's announcement** (2369): "justification for convergence" of the deep
   solver; Cor 4.3 is only an error bound, and Remark 4.3 leaves convergence open.
7. Typos without change of meaning: missing E at 2881; bracket mismatches at 2505-2510,
   2537-2538, 2819-2820; extra ')' at 3060; U, V vs calligraphic U, V (2640/2651); "g, h" for
   "g, f" at 378.
8. **Hardest to formalise**: Prop 4.1 (appendix; continuous-vs-discrete stability with the
   orthogonal martingale) and the infrastructure under everything here (Brownian filtration
   augmentation, matrix-valued Ito integral and isometry, MV-FBSDE solution concept with marginal
   laws). The Theorem 4.2 proof itself is elementary once that infrastructure and Theorem 3.2 /
   Prop 4.1 exist; Remark 4.1's convergence and decoupling-rate claims need MV-SDE regularity
   theory not present in Mathlib.
