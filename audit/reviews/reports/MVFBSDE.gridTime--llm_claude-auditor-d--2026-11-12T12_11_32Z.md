### RSZ:def:MV-fbsde, RSZ:eq:MV-fbsde_exp, RSZ:eq:MV-fbsde_exp_lambda, RSZ:eq:Theta_bar_exp, RSZ:eq:error_law_exp, RSZ:intro:notation-M2, RSZ:intro:notation-conditional-expectation, RSZ:intro:notation-grid, RSZ:sec2:driving-martingale, RSZ:sec2:solution-notion, RSZ:sec2:space-SN, RSZ:sec2:strong-orthogonality, RSZ:sec3:approximation: MVFBSDE.gridTime
Pins: manuscript RSZ 2007.07731v3; project 0e7b15c8643cb54f8926872c12acf0091a3aaf49; hash ec0979baedac5e593381ce747cb049fd (pl-fp-v1:a48d8b5974383149262eb993828c69b02d7006f379608179b9199331533c484c); source source=RSZ:intro:notation-conditional-expectation@1b362c74420c6f1c6b498bdde24d5d414e5461d1a6bbbcb09467518c1090a4c5 source=RSZ:intro:notation-grid@eb8eb8a0dbe87bc208b5f38a4e895b8f0f0269dd4a448b22875606f705bd3628
Reviewer: llm:claude-auditor-d (model, claude-auditor-d, self-declared); 2026-11-12T12:11:32Z; same model family as the author: unknown
Phase 1 specification (locked 2026-11-12T12:08:16Z):
# Reading (mine): grid times t_i (def:MVFBSDE.gridTime)

Passage l.754-759: pi_N = {t_i}_{i in {0,...,N}}, t_i = i tau_N = i T / N.
- Parameters: T, N, i with 0 <= i <= N. So t_0 = 0 and t_N = T.
- Edge: i > N is outside the paper (a Lean definition on all naturals would give t_i > T;
  harmless if only i <= N is used). N = 0 outside the paper.
- Also: U_i stands for U_{t_i} (l.770-774), and E_i is conditioning on F_{t_i} (l.760-763).

Comparison (verdict recorded 2026-11-12T12:10:47Z):
# Comparison: def:MVFBSDE.gridTime

Verdict: faithful with representation choices.

Lean: `gridTime T N k := k * stepSize T N` = k T / N, for every k : ℕ. Matches t_i = i tau_N
for 0 <= i <= N (t_0 = 0, t_N = T when N >= 1).

Witness: —
Verdict: faithful with representation choices — # Representation choices: def:MVFBSDE.gridTime

- Domain: k ranges over all naturals (callers pass `Fin (N+1)` or `Fin N` indices, see
  GridAdaptedL2, IsGridMartingale); values k > N are never used there. N = 0 gives 0 (see
  stepSize). Harmless.

Coverage (recorded with the verdict): every clause, in one Lean statement
Disagreements with the author's review (shown 2026-11-12T12:10:57Z): # Disagreements with the author's account: def:MVFBSDE.gridTime

None. The tool records no author review for this unit; the author's list of deviations
(audit/READINGS.md) describes this definition as I found it.
