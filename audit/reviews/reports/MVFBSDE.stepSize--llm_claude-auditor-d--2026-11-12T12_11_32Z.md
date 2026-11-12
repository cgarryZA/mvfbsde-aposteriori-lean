### RSZ:def:MV-fbsde, RSZ:eq:MV-fbsde_exp, RSZ:eq:MV-fbsde_exp_lambda, RSZ:eq:Theta_bar_exp, RSZ:eq:error_law_exp, RSZ:intro:notation-M2, RSZ:intro:notation-conditional-expectation, RSZ:intro:notation-grid, RSZ:sec2:driving-martingale, RSZ:sec2:solution-notion, RSZ:sec2:space-SN, RSZ:sec2:strong-orthogonality, RSZ:sec3:approximation: MVFBSDE.stepSize
Pins: manuscript RSZ 2007.07731v3; project 0e7b15c8643cb54f8926872c12acf0091a3aaf49; hash a8a80bf6aa8d49c536a5c8f21921f5c9 (pl-fp-v1:81b0206880925481e27e25be10fc992b664e0aae1c8079b737442a08bf51573a); source source=RSZ:intro:notation-grid@eb8eb8a0dbe87bc208b5f38a4e895b8f0f0269dd4a448b22875606f705bd3628
Reviewer: llm:claude-auditor-d (model, claude-auditor-d, self-declared); 2026-11-12T12:11:32Z; same model family as the author: unknown
Phase 1 specification (locked 2026-11-12T12:08:16Z):
# Reading (mine): the time step tau_N (def:MVFBSDE.stepSize)

Passage l.754-759: tau_N = T / N, for N in N (N >= 1) and T > 0 given.
- Parameters: T (real, T > 0 a standing assumption), N (natural, N >= 1).
- Edge: N = 0 is outside the paper; a Lean total division gives T/0 = 0, harmless as long as
  claims assume N >= 1 (to be checked in claims, not here).

Comparison (verdict recorded 2026-11-12T12:10:47Z):
# Comparison: def:MVFBSDE.stepSize

Verdict: faithful with representation choices.

Lean: `stepSize T N := T / N` with T : ℝ, N : ℕ. Matches tau_N = T/N. N = 0 is admitted and
gives 0 (total division).

Witness: —
Verdict: faithful with representation choices — # Representation choices: def:MVFBSDE.stepSize

- Totalisation: N : ℕ includes 0, where Lean's T/0 = 0. The paper only uses N >= 1. Harmless for
  the definition; whether claims exclude N = 0 where it matters belongs to those claims.
- T is any real; the standing assumption T > 0 belongs to the setting/claims.

Coverage (recorded with the verdict): every clause, in one Lean statement
Disagreements with the author's review (shown 2026-11-12T12:10:57Z): # Disagreements with the author's account: def:MVFBSDE.stepSize

None. The tool records no author review for this unit; the author's list of deviations
(audit/READINGS.md) describes this definition as I found it.
