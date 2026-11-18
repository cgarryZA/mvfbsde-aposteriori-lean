# Comparison: spec:MVFBSDE.PaperSpec.wp_bwd_imp_literal

## Common to the Section 2 units (Prop 2.1, Cor 2.2, Thm 2.5)

Matches (item by item against my locked reading):
- Generator: `Generator` = random b, sigma, f (of omega, t, theta, mu) and g (of omega, x, nu), with
  the paper's codomains. (H.1)(1) `MonotonicityH1`: full rank (rank = min m n), the sign conditions
  on alpha, beta1, beta2 exactly as printed, the expectation inequality for every t in [0,T] and all
  L^2 triples with the inner products against G^* dY, G^* dZ (trace inner product), G dX, and the
  terminal inequality. The incoherent "for a.s. omega" is dropped: fair. Bochner integrals are
  integrable here because of (H.1)(2)-(3), so no totalisation enters. (H.1)(2) `LipschitzH1`:
  a.s. omega, all t, mu in P_2, W_2 metric: as printed. (H.1)(3) `CoeffIntegrability`: coefficient at
  (0, delta_0) in L^2(F_t) for every t, g at (0, delta_0) in L^2(F_T).
- Scheme (2.3) `SolvesLambda`: every term as printed, a.s. for each i < N, laws of Theta_i, G and
  beta's shared by both solutions; (2.1) `SolvesScheme` = lambda = 1, no sources. Sources: grid
  values phi_i, psi_i, gamma_i in L^2(F_{t_i}), eta in L^2(F_T).
- S_N read on the whole interval (`LiteralInSN`): the four processes constant on [t_i, t_{i+1}) for
  i < N (value at T free), every value in L^2(F_t) for t in [0,T], M_0 = 0 a.s., M and M W^*
  (`Mat.outer`) martingales for F on [0,T] for all 0 <= s <= t <= T. This is exactly the literal
  reading of Definition 2.1 and its footnote.
- Driving martingale (`IsContinuousDriver`): W_t in L^2(F_t), jointly measurable, an F-martingale
  on [0,T], E_i[dW_i dW_i^*] = tau_N I_d a.s. for i < N, read on grid values.
- Grid, tau_N = T/N, t_i = i tau_N, increments, max over i in {0..N}, sums over i < N: as printed.

Representation choices I judge harmless:
- M^2 membership of (phi, psi, gamma) and of the coefficients at (0, delta_0) is represented by
  L^2(F_t) at each needed time; only grid values enter. Any grid family extends to a step process
  in M^2; with the per-time reading of "square integrable" (the one the paper's displays use,
  e.g. E|phi_i|^2) the two coincide.
- W in M^2 represented with joint measurability in (omega, t) (standard part of a process in M^2)
  and L^2 at each t.
- Measurability of the generator only per section (each t, each mu in P_2, jointly in
  (omega, theta)) instead of joint measurability in all arguments: weaker hypothesis. It is
  harmless for these statements: only grid times t in T*Q and finitely many laws per instance
  enter, and any generator meeting the Lean hypotheses can be modified off the countable set of
  times {qT} (replacing it by its section at t=0) into one jointly measurable in t with the same
  sections, still meeting (H.1); for the Lipschitz generator measurability in mu follows from
  continuity in (theta, mu) a.s. (Caratheodory). So no instance gains or loses force.
- xi_bar_0 typed R^n (the printed R^m is a typo; only R^n type-checks when m != n).
- Positivity of n, m, d, T, N, N_0: the paper's N starts at 1.

Departure: the standing assumptions of the Notation paragraph (l.732-734) -- a complete
probability space and a complete, right-continuous filtration -- are not hypotheses: the
proposition quantifies over every probability space and every filtration
(`MeasureTheory.Filtration ℝ m0`, P any probability measure on any measurable space). The
proposition is therefore stronger than the printed claim. For a proved statement this is a
harmless broadening (instantiate with the usual conditions). For a refuted statement it is not
harmless in general: I see no general way to transport a counterexample on a filtration without
the usual conditions to one with them (passing to the right-continuous augmentation preserves the
step processes' martingale property, but not the martingale property and the conditional
covariance of a general measurable driver W at grid times). A refutation refutes the printed
claim only if its witness's probability space and filtration satisfy them (they hold, e.g., on a
finite Omega with all atoms of positive mass and a filtration constant in time on cells, or after
the usual augmentation of a cadlag driver's filtration -- checkable on the witness).

Adaptedness of the coefficients: units without `Generator.IsAdapted` state (H.1) as printed;
units with it state the owner's convention. `IsAdapted` asks F_t (x) Borel measurability of
(omega, theta) for each t, mu, and F_T for g: a fair rendering of "adapted coefficients".

## Theorem 2.5 specifics
- Hypothesis `AssumptionH1` with xi_0 (measurability, (1), (2), (3) including xi_0 in
  L^2(F_0;R^n)); no adaptedness (printed (H.1)). W: one driver per grid, family fixed before N_0.
- Conclusion: exists N_0 >= 1, forall N >= N_0: (exists X Y Z M in S_N (whole interval) solving
  (2.1)) and (any two solutions in S_N have a.s. equal grid tuples). "Admits a unique solution":
  as printed; the uniqueness half reads equality on the grid tuple (see Corollary 2.2: Z_T is
  free, harmless).
- Weakest reading: here the whole-interval S_N makes the EXISTENCE half stronger (a solution
  must be a step process whose M and M W^* are martingales for F at all times, not only at grid
  times); the grid reading of Definition 2.1 ("defined on pi_N"; Proposition 2.4's proof calls
  S_N "the space of piecewise-constant processes on pi_N"; Remark 2.1's discrete-time martingale)
  is reasonable and weaker for existence. So for a refutation this clause is not the weakest
  reading on that point either: a refutation that rests on the whole-interval martingale
  conditions refutes only the literal reading of Definition 2.1. Likewise the per-grid driver
  family is the natural reading but stronger than the single-driver one; a witness with a
  constant family also refutes the single-driver reading.

## Verdict
Refutation not valid (coverage changed): the dropped standing assumptions on the space and
filtration make it stronger than the printed claim under any reading; in addition, for the
existence half, the whole-interval S_N is a stronger reading than the grid reading. A refutation
via non-adapted coefficients that fails under every reading of S_N, on a witness with the usual
conditions and a constant driver family, would refute the printed claim; that has to be checked
on the witness.

