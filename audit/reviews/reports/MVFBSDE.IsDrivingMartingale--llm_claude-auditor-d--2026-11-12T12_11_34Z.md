### RSZ:sec2:driving-martingale: MVFBSDE.IsDrivingMartingale
Pins: manuscript RSZ 2007.07731v3; project 0e7b15c8643cb54f8926872c12acf0091a3aaf49; hash e517a0a31d6e261c0000000000000000 (pl-fp-v1:4b6229008268c1bd3e32a0a155a60be117ec2d7aad7a24ba4326f873bda5ed27); source source=RSZ:sec2:driving-martingale@1f8fdb98608b5c5d8e3e0fc0f4e90b8bdc558c49ed2aa00b1515c6f9bc71412c
Reviewer: llm:claude-auditor-d (model, claude-auditor-d, self-declared); 2026-11-12T12:11:34Z; same model family as the author: unknown
Phase 1 specification (locked 2026-11-12T12:08:17Z):
# Reading (mine): the driving martingale W (def:MVFBSDE.IsDrivingMartingale)

Passage l.863-873: W = (W_t)_{t in [0,T]} in M^2(0,T;R^d) is a given (possibly
piecewise-constant) martingale such that for all i in {0..N-1}, E_i[Delta W_i (Delta W_i)^*] =
tau_N I_d.
- Conditions: (a) W in M^2: each W_{t_i} F_{t_i}-measurable and in L^2 (on the grid); (b) W a
  martingale w.r.t. F (on the grid: E[W_{i+1} | F_{t_i}] = W_i); (c) for each i < N,
  E[Delta W_i (Delta W_i)^* | F_{t_i}] = tau_N I_d a.s. (matrix equation, componentwise a.s.,
  l.742-746).
- Not required: W_0 = 0, independent increments, Gaussianity (the commented-out "with
  independent increments" is not part of the text).
- Ambiguity (mine): W is a continuous-time process, "possibly" piecewise constant, so W need
  not be constant between grid points; only its grid values enter the scheme and the
  estimates. A definition on grid values only, with the grid filtration, is the natural
  representation; the continuous-time martingale property between grid times is dropped
  (it is never used). The condition depends on N (tau_N), so W is driving for a given N.

Comparison (verdict recorded 2026-11-12T12:10:48Z):
# Comparison: def:MVFBSDE.IsDrivingMartingale

Verdict: faithful with representation choices.

Lean structure (fields shown by `show`; source read for σ-algebras): adaptedL2 (GridAdaptedL2:
each W_i in L^2(𝓕 t_i)), martingale (IsGridMartingale), condCov (for i : Fin N,
P[ΔW_i ΔW_i^* | 𝓕 t_i] =ᵐ τ_N • I_d, with outer, increment, stepSize, identity as reviewed).
Matches the three conditions of my reading; nothing added (no W_0 = 0, no independence).

Witness: —
Verdict: faithful with representation choices — # Representation choices: def:MVFBSDE.IsDrivingMartingale

- Grid values only: W is given by W_0..W_N, not as a process on [0,T]. Harmless, and in fact
  exact at the level of what the paper uses (my argument): every paper W restricts on the grid
  to a Lean driving martingale (the grid restriction of an F-martingale in M^2 is a grid
  martingale in L^2 with the same conditional covariance); conversely, any Lean W is the grid
  restriction of the F-martingale W'_t = E[W_{i+1} | F_t] on [t_i, t_{i+1}] (in M^2, equal to
  W_i at t_i, a cadlag version exists under the usual conditions), which satisfies the paper's
  condition. Only grid values of W enter the scheme and the estimator.
- The martingale property is the grid one (see IsGridMartingale); adaptedness and L^2 through
  GridAdaptedL2 (σ-algebra 𝓕 t_i, source read).
- The covariance condition uses Lean's conditional expectation, which is 0 for a
  non-integrable function; here W_i in L^2 makes the outer product integrable, so the
  condition has its meaning. Equality of matrix-valued functions a.e. = componentwise a.s.
  (l.742-746). No W_0 = 0 or independence is added, as in the paper.

Coverage (recorded with the verdict): every clause, in one Lean statement
Disagreements with the author's review (shown 2026-11-12T12:10:58Z): # Disagreements with the author's account: def:MVFBSDE.IsDrivingMartingale

The tool records no author review. With the author's account (row on (2.1)) I agree. It could be
strengthened by the argument I give in my detail: every Lean driving martingale is the grid
restriction of the paper's continuous-time W'_t = E[W_{i+1} | F_t] on [t_i, t_{i+1}], so the
grid representation loses nothing for W (unlike for M, where piecewise constancy is imposed).
No disagreement.
