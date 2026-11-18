# Comparison: spec:MVFBSDE.PaperSpec.stab_exp_single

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

## Proposition 2.1 specifics

- Quantifier order: hypotheses on (b, sigma, f, g) with G, alpha, beta1, beta2, L, then the
  driving martingale(s) W, then exists N_0 >= 1, exists C > 0, forall N >= N_0, lambda in [0,1],
  first tuple in S_N with its sources and xi_0 solving (2.3), second tuple with ANY generator gen'
  satisfying only measurability and (H.1)(3), its sources and xi_0' solving (2.3) with the same
  lambda, then the estimate. N_0, C may depend on W (fixed before them): the weakest reading I
  locked; they do not depend on N, lambda, the tuples, gen', the sources. As printed.
- LHS `errorSq`: sup over i in {0..N} of (E|X_i - X'_i|^2 + E|Y_i - Y'_i|^2) + sum_{i<N}
  E|Z_i - Z'_i|^2 tau + E|M_N - M'_N|^2, in [0, oo]. RHS: C times [E|xi_0 - xi_0'|^2
  + E|lam (g - g')(X'_N, law X'_N) + eta - eta'|^2 + sum_{i<N} (f-term + drift term + sigma-term)
  tau], coefficient differences along the SECOND (barred) solution Theta'_i = (X'_i, Y'_i, Z'_i).
  Matches the printed order and placement.
- `meanSq` is a lintegral in [0, oo]: a non-square-integrable difference (possible for gen', which
  has no Lipschitz bound) gives +oo, as in the paper; no totalisation to 0.
- The tuple equations `literalTuple ... = u` only name the grid tuples.

- Drift term: `lam • (b - b') + phi_i - phi'_i` inside the square, i.e. reading (A) of the
  arXiv v3 text, whose parenthesis after lambda_0 is never closed: the parenthesis closed after
  b-bar, parallel to the f, sigma and g terms and to the use of the estimate in the proof of
  Proposition 2.4. It is the reading the authors mean and the weaker target for a refutation
  (reading (B) is false already at lambda_0 = 0). Fair.

- Driving martingale: one W serving every grid (IsContinuousDriver for every N >= 1), fixed
  before N_0 (and C). This is reading (b) of my locked reading (e.g. Brownian motion; "the
  martingale W" of the Notation paragraph). It is a special case of reading (a) (constant
  family), hence a weaker claim than (a). Fair as a reading; less natural than (a) given
  "possibly piecewise-constant".

## Verdict
Clause states the arXiv v3 printing under reading (A), without adaptedness (the printed (H.1)),
with one driver for all grids. All readings are fair and, for a refutation, the weakest except for the
dropped standing assumptions on the space and filtration: refutation not valid as stated
(coverage changed) until those hypotheses are added or the witness is shown to meet them.
Note for the maintainer: under reading (A) a refutation must rest on non-adapted coefficients or
on the whole-interval space; the whole-interval reading makes this claim WEAKER (fewer tuples),
so it is a fair target.

