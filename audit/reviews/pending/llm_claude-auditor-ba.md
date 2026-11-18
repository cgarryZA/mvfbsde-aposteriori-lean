# Review report: llm:claude-auditor-ba (definition units)

Reviewer: an AI model of the author's family; promotion needs `--accept-same-family`. "Accepted" here
is not a human review. Readings, comparisons and details: `rsz/reviews/llm_claude-auditor-ba/`.
Export: `rsz/reviews/llm_claude-auditor-ba.json`.

| Unit | Verdict | Decisive reason |
|---|---|---|
| def:MVFBSDE.Generator.IsAdapted | faithful with representation choices | b, sigma, f measurable for F_t (x) Borel at every t in [0,T] and every law in P2; g for F_T (x) Borel: the composition property the proofs of Thm 3.2 and Lemma A.2 use ("adaptedness of the coefficients"); joint (not separate) measurability is the choice |
| def:MVFBSDE.Bridges.IsStepProcess | faithful with representation choices | constant on [t_i, t_{i+1}) for i < N, for every omega rather than a.s. (a modification is harmless) |
| def:MVFBSDE.Bridges.IsMartingaleOn | faithful | continuous-time martingale on [0,T]: adapted, integrable, E[M_t given F_s] = M_s a.s. for s <= t |
| def:MVFBSDE.Bridges.IsContinuousDriver | faithful with representation choices | W_t in L^2(F_t), martingale on [0,T], E_i[dW dW^*] = tau_N I_d for one N; adds joint measurability in (omega, t), part of "process in M^2" |
| def:MVFBSDE.Bridges.gridValues | faithful | U_i = U_{t_i}, i in {0..N} |
| def:MVFBSDE.Bridges.LiteralInSN | faithful | Definition 2.1 read literally: step processes, L^2(F_t) at every t, M_0 = 0 a.s., M and M W^* continuous-time martingales |
| def:MVFBSDE.Bridges.literalTuple | faithful with representation choices | grid values of the four processes; Z only at t_0..t_{N-1} (Z_N never used) |
| def:MVFBSDE.PaperSpec.StabilityFromAdapted | broader | Prop 2.1 estimate from N0 with C, quantified over grid S_N (InSN) and grid drivers, which contain the literal S_N via gridValues/literalTuple; second generator (H.1)(3) + adapted; drift term in reading lam(b - bbar) + phi - phibar |
| def:MVFBSDE.PaperSpec.UniformStabilityAdapted | broader | C fixed before d, the probability space, the filtration and the generator (only N0 after): stronger than Prop 2.1 as printed (C per generator); the uniformity is what Prop 2.4 and Remark 3.1 presuppose; no completeness of F required |

Counts: faithful 3, faithful with representation choices 4, broader 2.

## Problems

- **def:MVFBSDE.PaperSpec.StabilityFromAdapted — broader.** The solutions range over the grid
  version of S_N (grid martingale and grid strong orthogonality, grid driver) instead of the printed
  continuous-time S_N; since they are universally quantified, the Lean statement is stronger and
  implies the printed one through gridValues/literalTuple. The unclosed parenthesis of the drift term
  is resolved as lam(b - bbar) + phi - phibar; the other printing (lam(b - bbar + phi - phibar)) is not
  covered by this definition and needs its own clause. The printed xibar_0 in L^2(F_0; R^m) is read as
  R^n. Fix: none needed; to make the coverage explicit, a checked bridge from LiteralInSN /
  IsContinuousDriver to InSN / IsDrivingMartingale would turn the instantiation into a Lean fact.
- **def:MVFBSDE.PaperSpec.UniformStabilityAdapted — broader.** C depends only on (n, m, T, G, alpha,
  beta1, beta2, L), uniformly in d, Omega, P, F and the generator; Prop 2.1 prints C per generator.
  Stronger, so it implies the printed claim; a refutation of this form would not refute Prop 2.1.
  Fix: none needed for a positive statement; any refutation clause should use the per-generator form.

Notes for other units (not problems of these definitions): with a general filtration the paper's
existence construction (Lemma 2.3) yields only the grid martingale property, so an existence claim stated
with LiteralInSN (continuous-time martingales) asks more than the paper's construction shows.
