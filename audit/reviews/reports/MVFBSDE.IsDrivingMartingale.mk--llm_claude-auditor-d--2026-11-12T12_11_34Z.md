### RSZ:sec2:driving-martingale: MVFBSDE.IsDrivingMartingale.mk
Pins: manuscript RSZ 2007.07731v3; project 0e7b15c8643cb54f8926872c12acf0091a3aaf49; hash e3701e1798d5321b0000000000000000 (pl-fp-v1:4f8014bb89669b931c8091d05cce54c3501475cef36c58abb25c8ae364f21a3f); source —
Reviewer: llm:claude-auditor-d (model, claude-auditor-d, self-declared); 2026-11-12T12:11:34Z; same model family as the author: unknown
Phase 1 specification (locked 2026-11-12T12:08:17Z):
# Reading (mine): constructor of the driving-martingale structure (def:MVFBSDE.IsDrivingMartingale.mk)

Read with IsDrivingMartingale (see its reading). The constructor should take exactly: grid
values in L^2(F_{t_i}; R^d), the martingale property on the grid, and
E_i[Delta W_i (Delta W_i)^*] = tau_N I_d a.s. for i < N; faithful iff the structure has those
fields and no others (e.g. no W_0 = 0, no independence).

Comparison (verdict recorded 2026-11-12T12:10:48Z):
# Comparison: def:MVFBSDE.IsDrivingMartingale.mk

Verdict: faithful with representation choices.

The constructor of IsDrivingMartingale: takes exactly GridAdaptedL2, IsGridMartingale and the
conditional covariance identity for every i < N. Judged with the structure: same verdict.

Witness: —
Verdict: faithful with representation choices — # Representation choices: def:MVFBSDE.IsDrivingMartingale.mk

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
Disagreements with the author's review (shown 2026-11-12T12:10:59Z): # Disagreements with the author's account: def:MVFBSDE.IsDrivingMartingale.mk

The tool records no author review. With the author's account (row on (2.1)) I agree. It could be
strengthened by the argument I give in my detail: every Lean driving martingale is the grid
restriction of the paper's continuous-time W'_t = E[W_{i+1} | F_t] on [t_i, t_{i+1}], so the
grid representation loses nothing for W (unlike for M, where piecewise constancy is imposed).
No disagreement.
