# Review report: Section 4 finite-horizon setting (reviewer llm:claude-auditor-bb)

This is a model reviewer of the author's family, not a human review. Readings, comparisons and
details are in `rsz/reviews/llm_claude-auditor-bb/`. All eleven readings were locked before any
Lean was shown (revealed_by empty at each lock). None of these units has a defining passage: the
paper uses these objects without defining them, so each reading fixes the standard meaning the
text points to (Notation; Section 4 opening; (1.1)).

| unit | verdict | decisive reason |
|---|---|---|
| def:MVFBSDE.Bridges.BrownianMotionOn | faithful with representation choices | 1-d standard BM on [0,T]; a.s. start and continuity; adds joint measurability on [0,T] x Omega, which the other fields do not imply but which holds for an indistinguishable version |
| def:MVFBSDE.Bridges.BrownianSettingOn | faithful with representation choices | d independent coordinate BMs (independent as paths) = d-dim standard BM; F_0 <= m0 independent of the whole path; completeness not assumed; P a probability measure only by the Gaussian field (T > 0) |
| def:MVFBSDE.Bridges.BrownianSettingOn.pathSigma | faithful | sigma(W^k_s : k, 0 <= s <= t min T) |
| def:MVFBSDE.Bridges.BrownianSettingOn.rawFiltration | faithful | F_0 v pathSigma t |
| def:MVFBSDE.Bridges.BrownianSettingOn.filtration | faithful with representation choices | augmentation by m0-measurable P-null sets (the paper's on a complete space); right-continuity holds as a fact, not built in |
| def:MVFBSDE.Bridges.BrownianSettingOn.Wv | faithful | the coordinates as a vector of EuclideanSpace R (Fin d) |
| def:MVFBSDE.Bridges.BrownianSettingOn.gridW | faithful | W at t_i = i T/N, i = 0..N |
| def:MVFBSDE.elemIntegral | faithful | sum xi_i (w_{t_{i+1} min t} - w_{t_i min t}), left-point |
| def:MVFBSDE.IsItoIntegralAt | faithful with representation choices | L^2 limit along every F-adapted simple approximating sequence: the Ito integral for an F-BM and an integrand in the class; holds for every J when no approximating sequence exists |
| def:MVFBSDE.IsMatItoIntegralAt | faithful with representation choices | row a = sum_j int H^{aj} dW^j, a.s.; inherits the degenerate case of IsItoIntegralAt |
| def:MVFBSDE.SolvesMVFBSDEOn | faithful with representation choices | (1.1) for each t, a.s., in M^2 for the augmented filtration; adds progressivity of Z and of sigma(., Theta, Law Theta) and a.s. integrability of b, f along the solution: versions or conditions for the printed integrals to be defined |

Counts: faithful 5, faithful with representation choices 6, any other verdict 0.

## Problems

No unit has a verdict outside the two "faithful" verdicts. Points the maintainer should weigh,
because a stricter reading could call them `narrower`:

- BrownianMotionOn (and through it BrownianSettingOn): `joint_measurable` is an added field. It
  excludes versions of a Brownian motion that a "W_0 = 0 a.s., continuous a.s." definition admits
  (for example, one changed on a measurable null singleton by a non-Borel function of t).
  I counted it as a choice of version: every Brownian motion has an indistinguishable version
  that satisfies it, with the same augmented filtration, Ito integrals and laws, and it holds
  outright when every path is continuous. A fix, if wanted: derive joint measurability from a
  version in a lemma instead of a field, or say in the docstring that a version is chosen.
- SolvesMVFBSDEOn: Z must be progressive (paper: "adapted"), and sigma(., Theta, Law(Theta))
  must be an Ito integrand. A paper solution with a non-progressive version is not a Lean
  solution as it stands, but its progressive modification is, and every quantity of Prop 4.1,
  Thm 4.2 and Cor 4.3 is the same for it. The progressivity of sigma(...) also needs adapted
  coefficients (the project's standing assumption) and a progressive version of X, Y.
- IsItoIntegralAt / IsMatItoIntegralAt: when the integrand has no adapted simple approximants,
  the predicate holds for every J. This is harmless in SolvesMVFBSDEOn, which requires
  IsItoIntegrand. Any other statement that uses these predicates without that hypothesis would
  leave the integral arbitrary, so it should be checked.
- I did not see the bodies of `LevyStochCalc.Probability.aug` and `SimplePredictable` in
  `review show`. After locking, I read those two definitions in the dependency library
  (`.lake/packages/LevyStochCalc`) and nothing else there.
- Step 3 showed no author's account for any unit. I did not open `audit/READINGS.md`, because
  this session's instructions put it off limits, so the disagreements say "none" only for want
  of an account.
