### RSZ:def:MV-fbsde, RSZ:sec2:driving-martingale, RSZ:sec2:solution-notion, RSZ:sec2:space-SN, RSZ:sec2:strong-orthogonality, RSZ:sec3:approximation: MVFBSDE.IsGridMartingale
Pins: manuscript RSZ 2007.07731v3; project 0e7b15c8643cb54f8926872c12acf0091a3aaf49; hash 8690d1dc1e6388560000000000000000 (pl-fp-v1:521f1d46f15d0cecca24a9062611a4fbcc6c754051d2198369e21dbf7cd39add); source source=RSZ:sec2:driving-martingale@1f8fdb98608b5c5d8e3e0fc0f4e90b8bdc558c49ed2aa00b1515c6f9bc71412c
Reviewer: llm:claude-auditor-d (model, claude-auditor-d, self-declared); 2026-11-12T12:11:33Z; same model family as the author: unknown
Phase 1 specification (locked 2026-11-12T12:08:17Z):
# Reading (mine): martingale on the grid (def:MVFBSDE.IsGridMartingale)

Passages: Definition 2.1 (M in S_N is "a martingale process" with M_0 = 0, strongly orthogonal
to W; footnote: M W^* is a martingale), the driving martingale W, Section 3.
- Object: a process given by grid values M_0..M_N (constant on [t_i, t_{i+1})) is a martingale
  w.r.t. F. My reading of the discrete content: each M_i is F_{t_i}-measurable and integrable
  (here in fact L^2), and E[M_{i+1} | F_{t_i}] = M_i a.s. for i in {0..N-1}.
- Ambiguity (mine): literally, a continuous-time piecewise-constant process is an
  F-martingale iff additionally E[M_{i+1} | F_t] = M_i for all t in [t_i, t_{i+1}), which is
  stronger than the grid condition when F carries information strictly between grid times.
  The paper's phrase "defined on pi_N" and its use (only E_i of increments appears in the
  proofs) support the grid reading; I accept the discrete reading with filtration
  (F_{t_i})_{i}, and note the difference.
- M_0 = 0 and strong orthogonality are separate conditions of S_N, not part of "martingale".
- Values: R^m (for M), R^d (W), R^{m x d} (M W^*); the definition should be generic.
- Edge: i ranges over 0..N-1 for the martingale identity; values beyond N irrelevant.

Comparison (verdict recorded 2026-11-12T12:10:48Z):
# Comparison: def:MVFBSDE.IsGridMartingale

Verdict: faithful with representation choices.

Lean structure (source read for the σ-algebra): fields adapted (each U_i strongly measurable
for 𝓕 t_i), integrable (each U_i under P), condExp_succ (P[U_{i+1} | 𝓕 t_i] =ᵐ U_i for
i : Fin N). Matches my discrete reading of "martingale process" on pi_N exactly; index ranges
0..N and 0..N-1 correct; a.s. qualifier present. M_0 = 0 and strong orthogonality are not
part of it (as in my reading, they are separate S_N conditions).

Witness: —
Verdict: faithful with representation choices — # Representation choices: def:MVFBSDE.IsGridMartingale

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
Disagreements with the author's review (shown 2026-11-12T12:10:58Z): # Disagreements with the author's account: def:MVFBSDE.IsGridMartingale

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
