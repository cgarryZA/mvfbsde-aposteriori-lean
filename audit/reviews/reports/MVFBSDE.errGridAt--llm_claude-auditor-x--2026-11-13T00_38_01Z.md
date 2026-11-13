### RSZ:eq:TrueError: MVFBSDE.errGridAt
Pins: manuscript RSZ 2007.07731v3; project f27b6eba63eeb254c1c11ffd47b403e8d40bb0d5; hash 6cbab7ad3e20a232f31cd38abf833330 (pl-fp-v1:9aa637f173a21ca322e6e9de97ff453ee02296dca8aba58103b643ab6ceca8ee); source —
Reviewer: llm:claude-auditor-x (model, claude-auditor-x, self-declared); 2026-11-13T00:38:01Z; same model family as the author: unknown
Phase 1 specification (locked 2026-11-13T00:36:54Z):
# Reading of the passage for def:MVFBSDE.errGridAt (claim RSZ:eq:TrueError, line 3478)

This is my interpretation of the paper (arXiv v3, Section 5.1, display (5.5), label eq:TrueError).

## The object the definition should capture

The left-hand side of (5.5): the squared approximation error "on the grid" of a numerical
solution (X^P, Y^P, Z^P) (hats in the paper) against the true solution (X, Y, Z) of the
one-dimensional linear MV-FBSDE (5.1):

  max_{0 <= i <= N} ( E|X_i - Xhat_i|^2 + E|Y_i - Yhat_i|^2 ) + sum_{i=0}^{N-1} E|Z_i - Zhat_i|^2 * tau_N.

## Parameters and conventions

- Grid: uniform partition pi_N = {t_i}, t_i = i tau_N, tau_N = T/N, N >= 1 (Section 2 notation,
  line ~759, repeated at ~3356). Index set for X, Y: i in {0, ..., N} (max includes both ends);
  for Z: i in {0, ..., N-1} (sum, N terms), each weighted by tau_N = T/N.
- X_i, Y_i, Z_i are the true solution's processes evaluated at the grid times: X_{t_i}, Y_{t_i},
  Z_{t_i}. The paper does not spell this out at (5.5); I read it from the right-hand side, which
  substitutes Y_{t_i} = eta_{t_i} X_{t_i} + xi_{t_i} and Z_i = sigma eta_i (= sigma eta_{t_i}),
  i.e. pointwise values. Pointwise evaluation of Z is meaningful here because Z_t = sigma eta_t is
  deterministic and continuous (line ~3340). An alternative reading (Z_i = the L2 time-average
  (1/tau_N) E_i int_{t_i}^{t_{i+1}} Z_t dt, as \bar Z_i in the proofs) is not supported by the
  text of (5.5); I take the pointwise reading.
- Xhat_i, Yhat_i, Zhat_i: random variables indexed by i (the numerical solution); Zhat_i needed
  only for i < N (Zhat_N not defined in the scheme; Yhat_N = c_g Xhat_N).
- |.|: absolute value (one-dimensional). A generic version using the Euclidean / Frobenius norm
  squared on R^n, R^m, R^{m x d} would be a harmless generalisation.
- E: expectation under the underlying probability measure P. The paper presupposes all
  quantities square integrable (the solution in S^2/H^2, the scheme's outputs in L^2); it does
  not say what happens otherwise.
- The quantity is a nonnegative real number (sum of a max of nonnegative terms and a nonnegative
  sum).
- The definition itself is only the left-hand side; the "= ... + O(N^{-2})" asymptotic identity is
  a claim about it, not part of the definition. The definition does not depend on (5.1)
  specifically: it makes sense for any processes X, Y, Z on [0,T] and any grid-indexed random
  variables.

## Edge cases / what is left open

- N = 0 is excluded (tau_N = T/N).
- Non-square-integrable inputs: undefined in the paper; a Lean totalisation (Bochner integral
  of a non-integrable function = 0) would differ there but is irrelevant where the paper uses it.
- Order of max and sum: the max is over the X and Y terms jointly (max of the sum of the two
  expectations), not max of each separately; the Z sum is outside the max.

Comparison (verdict recorded 2026-11-13T00:37:41Z):
# Comparison: def:MVFBSDE.errGridAt against the left-hand side of (5.5) (RSZ:eq:TrueError)

Lean (as `review show` gives it): for P, T, N, processes X : R -> Omega -> R^n,
Y : R -> Omega -> R^m, grid values Zg : Fin N -> Omega -> R^{m x d}, and grid-indexed
Xh, Yh : Fin (N+1) -> ..., Zh : Fin N -> ...,

  errGridAt = (sup_{i : Fin (N+1)} (meanSq P (X(t_i) - Xh_i) + meanSq P (Y(t_i) - Yh_i)))
              + sum_{i : Fin N} meanSq P (Zg_i - Zh_i) * ofReal(T/N),

with t_i = gridTime T N i = i * (T/N), meanSq P U = lintegral of ||U||_e^2 (value in [0, infinity]),
Vec k = EuclideanSpace R (Fin k), Mat k l = EuclideanSpace R (Fin k x Fin l) (Frobenius norm).

## What matches
- Index ranges: max over i = 0..N for the X and Y terms (Fin (N+1), nonempty, so the sup is a
  max); sum over i = 0..N-1 for Z (Fin N). Matches my reading.
- Structure: the max is taken of the sum of the X and Y second moments jointly; the Z sum is
  outside the max and each term is weighted by tau_N = T/N. Matches.
- X_i, Y_i are the true processes evaluated at grid times t_i = i T / N (uniform grid). Matches.
- Squared error is E|.|^2 with the Euclidean norm; for the paper's one-dimensional example
  (n = m = d = 1), the norm on EuclideanSpace R (Fin 1) and on Fin 1 x Fin 1 is the absolute value.
- Xh_i, Yh_i for i <= N and Zh_i for i < N, as the scheme provides them.

## What differs (representation choices; see detail)
1. The Z term takes the grid values Zg_i as an input rather than evaluating a process Z at t_i.
   The paper's Z_i is recovered by Zg_i := Z_{t_i} (here sigma eta_{t_i}, deterministic). The
   definition is therefore agnostic to the pointwise-vs-averaged question I flagged in the
   reading; whether (5.5) is stated with Z_{t_i} is a matter for the unit that uses this
   definition, not for this one.
2. Values in [0, infinity] via the lower Lebesgue integral: equal to the paper's real number
   whenever all differences are square integrable (the paper's setting), and infinity otherwise
   (where the paper's quantity is undefined, or infinite). No silent zero from a Bochner
   integral.
3. General dimensions n, m, d with Euclidean and Frobenius norms, a harmless generalisation of
   the scalar example.
4. N = 0 is not excluded (T/0 = 0 in Lean, empty Z sum); the paper never uses N = 0.

No measurability or sub-sigma-algebra enters the definition (meanSq uses the ambient
sigma-algebra of P), so I did not need to read the source for the pitfall noted in the brief.

## Verdict
Faithful with representation choices; coverage full; basis direct.

Witness: —
Verdict: faithful with representation choices — Representation choices, and why each is harmless:
1. Zg (grid values of Z) is a parameter instead of a process evaluated at t_i: instantiating
   Zg_i := Z_{t_i} gives exactly the paper's sum_{i<N} E|Z_i - Zhat_i|^2 tau_N; the definition
   adds no constraint and loses none. (Users of the definition must pass Z_{t_i}; that is checked
   in the claim unit, not here.)
2. ENNReal value via lintegral of ||.||_e^2: equals the paper's real value for square-integrable
   inputs (the paper's setting); infinity otherwise rather than a junk 0.
3. Vec n / Mat m d with Euclidean / Frobenius norms instead of scalars: with n = m = d = 1 the
   norm is the absolute value, so the paper's example is the special case.
4. N = 0 allowed (T/0 = 0): outside the paper's range N >= 1; no effect for N >= 1.

Coverage (recorded with the verdict): every clause, in one Lean statement
Disagreements with the author's review (shown 2026-11-13T00:37:41Z): None. The author's account (READINGS.md row 75) matches my reading and comparison: X, Y evaluated
at t_i, the grid values of Z supplied as an argument because a control has no canonical value at
a time. Whether the user of the definition supplies Z_{t_i} = sigma eta_{t_i} belongs to the
review of the statement of (5.5), not to this definition.
