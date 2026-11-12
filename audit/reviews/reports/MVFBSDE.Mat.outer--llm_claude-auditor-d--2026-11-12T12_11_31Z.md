### RSZ:def:MV-fbsde, RSZ:sec2:driving-martingale, RSZ:sec2:solution-notion, RSZ:sec2:space-SN, RSZ:sec2:strong-orthogonality, RSZ:sec3:approximation: MVFBSDE.Mat.outer
Pins: manuscript RSZ 2007.07731v3; project 0e7b15c8643cb54f8926872c12acf0091a3aaf49; hash 1f5ef097740ad66877a8f67e71cda1cc (pl-fp-v1:25c9e919425da6defb66be5b67f4019e20c9b222dd6e95f08c5e26a7813420f1); source source=RSZ:sec2:driving-martingale@1f8fdb98608b5c5d8e3e0fc0f4e90b8bdc558c49ed2aa00b1515c6f9bc71412c
Reviewer: llm:claude-auditor-d (model, claude-auditor-d, self-declared); 2026-11-12T12:11:31Z; same model family as the author: unknown
Phase 1 specification (locked 2026-11-12T12:08:15Z):
# Reading (mine): outer product (def:MVFBSDE.Mat.outer)

Passages: the condition E_i[Delta W_i (Delta W_i)^*] = tau_N I_d (l.871-873), and strong
orthogonality: the process M_t W_t^* (footnote of Definition 2.1, l.1126-1130) is a martingale.
- Object: for u in R^p, v in R^q, u v^* in R^{p x q}, (u v^*)_{kl} = u_k v_l. Here
  (p,q) = (d,d) for Delta W (Delta W)^*, and (m,d) for M W^*.
- Order matters: u v^* with u first (M W^* is m x d, not d x m). For the symmetric case d x d
  it does not.

Comparison (verdict recorded 2026-11-12T12:10:46Z):
# Comparison: def:MVFBSDE.Mat.outer

Verdict: faithful.

Lean: `outer u w := ofMatrix (Matrix.vecMulVec u w)`, entries u_i w_j, in Mat k l: u w^* with
u first. Matches Delta W (Delta W)^* (k = l = d) and M W^* (m x d).

Witness: —
Verdict: faithful
Coverage (recorded with the verdict): every clause, in one Lean statement
Disagreements with the author's review (shown 2026-11-12T12:10:56Z): # Disagreements with the author's account: def:MVFBSDE.Mat.outer

None. The tool records no author review for this unit; the author's list of deviations
(audit/READINGS.md) describes this definition as I found it.
