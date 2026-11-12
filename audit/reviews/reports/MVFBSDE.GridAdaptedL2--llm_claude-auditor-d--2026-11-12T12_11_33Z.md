### RSZ:def:MV-fbsde, RSZ:eq:MV-fbsde_exp_lambda, RSZ:intro:notation-M2, RSZ:sec2:driving-martingale, RSZ:sec2:solution-notion, RSZ:sec2:space-SN, RSZ:sec3:approximation: MVFBSDE.GridAdaptedL2
Pins: manuscript RSZ 2007.07731v3; project 0e7b15c8643cb54f8926872c12acf0091a3aaf49; hash 2f2bbe48080ec069f3f4278a50a0f847 (pl-fp-v1:74a8320f4f1acd4499da73a88f965ee34405e22d2a6eeca9911637b37c0c0c9a); source source=RSZ:intro:notation-M2@6cb381839ba4ab38bf582b823563d3163b93812e61523429f9f310a1c36abb03
Reviewer: llm:claude-auditor-d (model, claude-auditor-d, self-declared); 2026-11-12T12:11:33Z; same model family as the author: unknown
Phase 1 specification (locked 2026-11-12T12:08:17Z):
# Reading (mine): grid processes in M^2 (def:MVFBSDE.GridAdaptedL2)

Passages: M^2(0,T;R^n) (l.806-808): F-adapted R^n-valued square integrable processes;
Definition 2.1 (S_N: tuples in M^2 "defined on pi_N", constant on [t_i, t_{i+1}) for i < N);
(2.3) (phi, psi, gamma in M^2); Section 3 (approximations in S_N); W in M^2.
- Object: for a process given by its grid values U_0, ..., U_N (U_t = U_i on [t_i, t_{i+1}),
  U_T = U_N), membership in M^2 on pi_N reduces to: for each i in {0..N}, U_i is
  F_{t_i}-measurable and E|U_i|^2 < infinity, i.e. U_i in L^2(F_{t_i}; R^n).
  Justification (mine): adaptedness of the piecewise-constant path at t = t_i gives
  F_{t_i}-measurability of U_i, and conversely U_i F_{t_i}-measurable gives F_t-measurability for
  t >= t_i. Square integrability: the paper does not say which norm (E int |U_t|^2 dt or
  sup_t E|U_t|^2); with the dt-integral U_N would not be constrained (a single point), but the
  paper evidently uses Y_N, X_N in L^2 (terminal condition, estimator). So I read: every grid
  value i = 0..N in L^2(F_{t_i}).
- Index range must include i = N. Filtration must be F_{t_i} = F at time i T/N.
- Edge: values at i > N irrelevant.

Comparison (verdict recorded 2026-11-12T12:10:48Z):
# Comparison: def:MVFBSDE.GridAdaptedL2

Verdict: faithful with representation choices.

Lean: `GridAdaptedL2 P 𝓕 T N U := ∀ i : Fin k, MemL2At P (𝓕 (gridTime T N i)) (U i)`, with U
indexed by Fin k (per its docstring, k = N+1 or k = N; I take k = N to serve given processes such as
phi, psi, gamma, whose value at t_N never enters). I read the
declaration's own source text (`lean_source` of `show`): the σ-algebra is 𝓕 at the grid time t_i = iT/N. This is my
reading of M^2(0,T) on pi_N: every grid value U_i in L^2(F_{t_i}), i = 0..N, including
i = N.

Witness: —
Verdict: faithful with representation choices — # Representation choices: def:MVFBSDE.GridAdaptedL2

- Processes are given by their grid values (Fin (N+1) or Fin N -> Omega -> E) instead of
  piecewise-constant processes on [0,T]. Harmless: a process constant on [t_i, t_{i+1}) is
  determined by its grid values; it is F-adapted iff each U_i is F_{t_i}-measurable; and the
  paper uses each grid value in L^2 (including U_N). (My interpretation: the paper does not say
  which M^2 norm it uses; with the dt-integral U_N would be unconstrained, and the Lean
  requires U_N in L^2. Since the paper uses X_N, Y_N, M_N in L^2 throughout, I read this as the
  paper's intent.)
- The filtration is a Mathlib `Filtration ℝ m0` (indexed by all reals), only evaluated at grid
  times in [0, T]. Harmless: any filtration on [0,T] extends to such a family. Completeness and
  right-continuity of F are not part of this definition (they are setting assumptions).
- With index Fin N (e.g. phi, psi, gamma, if used so) only i < N are constrained; the paper's values at
  t_N never enter (2.3). Harmless.

Coverage (recorded with the verdict): every clause, in one Lean statement
Disagreements with the author's review (shown 2026-11-12T12:10:58Z): # Disagreements with the author's account: def:MVFBSDE.GridAdaptedL2

The tool records no author review. One point of the author's list of deviations (row on M^2):
it says the readings of "square integrable" agree on grid processes. They do not quite: with
the norm E int_0^T |U_t|^2 dt, the value U_N = U_T sits on a single point and is not
constrained, while GridAdaptedL2 requires U_N in L^2(F_T). The Lean is the right reading (the
paper uses X_N, Y_N, M_N in L^2 throughout), but the account should say that it picks that
reading rather than that the readings agree. No disagreement with the definition itself.
