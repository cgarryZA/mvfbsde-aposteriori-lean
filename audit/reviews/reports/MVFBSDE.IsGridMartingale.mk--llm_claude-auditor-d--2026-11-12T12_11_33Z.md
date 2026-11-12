### RSZ:def:MV-fbsde, RSZ:sec2:driving-martingale, RSZ:sec2:solution-notion, RSZ:sec2:space-SN, RSZ:sec2:strong-orthogonality, RSZ:sec3:approximation: MVFBSDE.IsGridMartingale.mk
Pins: manuscript RSZ 2007.07731v3; project 0e7b15c8643cb54f8926872c12acf0091a3aaf49; hash eb5e2568ae3d7a120000000000000000 (pl-fp-v1:321269dee459cba3c707bb91f73c0464a45ec5c3c5b42802928735ef2ae28474); source —
Reviewer: llm:claude-auditor-d (model, claude-auditor-d, self-declared); 2026-11-12T12:11:33Z; same model family as the author: unknown
Phase 1 specification (locked 2026-11-12T12:08:17Z):
# Reading (mine): constructor of the grid martingale structure (def:MVFBSDE.IsGridMartingale.mk)

Read with IsGridMartingale (see its reading): the constructor packages the fields of that
structure, which should be exactly: adaptedness of each M_i to F_{t_i} (i <= N), integrability
(or L^2) of each M_i, and E[M_{i+1} | F_{t_i}] = M_i a.s. for i < N. Judged on the same
passages; faithful iff the structure's fields are those conditions and nothing more.

Comparison (verdict recorded 2026-11-12T12:10:48Z):
# Comparison: def:MVFBSDE.IsGridMartingale.mk

Verdict: faithful with representation choices.

The constructor of IsGridMartingale: it takes exactly the three fields (adapted to
𝓕 t_i, as the source shows despite the elided σ-algebra in `show`; integrable; conditional
expectation identity for i < N). Judged with the structure: same verdict and choices.

Witness: —
Verdict: faithful with representation choices — # Representation choices: def:MVFBSDE.IsGridMartingale.mk

- Discrete-time reading (my interpretation, stated in my locked reading): the martingale
  property is required only for the grid σ-algebras F_{t_i}: E[U_{i+1} | F_{t_i}] = U_i a.s.
  for i < N, with U_i F_{t_i}-measurable (I read the declaration's source: the field is
  `StronglyMeasurable[𝓕 (gridTime T N i)]`, the grid σ-algebra, not m0) and integrable. Read
  literally, a piecewise-constant process on [0,T] is an F-martingale only if moreover
  E[U_{i+1} | F_t] = U_i for t in (t_i, t_{i+1}), which is stronger when F has information
  between grid times. I take the discrete reading as the paper's: (a) S_N consists of tuples
  "defined on pi_N"; (b) Remark 2.1 speaks of "the discrete-time martingale (W_i)"; (c) the
  paper's own construction of M (Kunita-Watanabe decomposition on the grid) yields only the
  grid martingale property, so the literal reading would make its existence claim unproved.
  This is an interpretation; a reviewer holding the literal reading would call the Lean
  broader (weaker condition on M). Recorded here so the maintainer can see it.
- Integrability (not L^2) in the structure itself: harmless, the L^2 condition is
  GridAdaptedL2, imposed separately where the paper requires M^2.
- Generic target E (normed, complete): used for R^m, R^d and (via outer products) matrices.

Coverage (recorded with the verdict): every clause, in one Lean statement
Disagreements with the author's review (shown 2026-11-12T12:10:58Z): # Disagreements with the author's account: def:MVFBSDE.IsGridMartingale.mk

The tool records no author review. On the author's list of deviations (row on Definition 2.1
and its footnote): it justifies the grid martingale by the grid reading of S_N and the tower
property. I agree with the choice but not with the account's completeness: for a process on
[0,T] constant on [t_i, t_{i+1}), being an F-martingale also requires E[M_{i+1} | F_t] = M_i
for t strictly between grid times, which the grid condition does not give when F carries
information there (the paper's F is "in general larger" than the noise's filtration,
l.736-740). So "only grid values enter" does not by itself settle it; the account should say
the grid property is weaker than the literal continuous-time one, and justify the choice (for
instance: the paper's own construction of M by the Kunita-Watanabe decomposition on the grid
gives only the grid property, and Remark 2.1 speaks of the discrete-time martingale).
