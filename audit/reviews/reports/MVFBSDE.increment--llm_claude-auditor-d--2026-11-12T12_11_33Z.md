### RSZ:def:MV-fbsde, RSZ:eq:MV-fbsde_exp, RSZ:eq:MV-fbsde_exp_lambda, RSZ:eq:Theta_bar_exp, RSZ:eq:error_law_exp, RSZ:intro:notation-difference, RSZ:sec2:driving-martingale, RSZ:sec2:solution-notion: MVFBSDE.increment
Pins: manuscript RSZ 2007.07731v3; project 0e7b15c8643cb54f8926872c12acf0091a3aaf49; hash 15a53b741720aa7e93c24c8fccba5b16 (pl-fp-v1:072033cbf26f0c102d46bf75f72b2d1bec37bb84531380ae8b690881c2ffff28); source source=RSZ:intro:notation-difference@1e7c5142818a41d066cc74ec0f6a0368be5a86f285fd7cadb3a4db14a6942a45
Reviewer: llm:claude-auditor-d (model, claude-auditor-d, self-declared); 2026-11-12T12:11:33Z; same model family as the author: unknown
Phase 1 specification (locked 2026-11-12T12:08:16Z):
# Reading (mine): the difference operator Delta (def:MVFBSDE.increment)

Passage l.764-768: Delta U_i = U_{t_{i+1}} - U_{t_i} for i in {0,...,N-1} and any process U on
[0,T]; with the convention U_i = U_{t_i}, Delta U_i = U_{i+1} - U_i (forward difference, later
value minus earlier). Applied to X, Y, M, W in (2.1), (2.3), (3.1), the auxiliary processes.
- Sign/orientation: forward difference; a backward difference U_i - U_{i-1} would be wrong.
- Edge: i = N not in range (a Lean definition on all of N is harmless if only i < N is used).
- Pointwise in omega: Delta U_i is the random variable omega -> U_{i+1}(omega) - U_i(omega).

Comparison (verdict recorded 2026-11-12T12:10:47Z):
# Comparison: def:MVFBSDE.increment

Verdict: faithful.

Lean: for U : Fin (N+1) -> Omega -> E and i : Fin N, `increment U i ω = U (i+1) ω - U i ω`
(i.succ, i.castSucc). Forward difference, i in {0..N-1}, pointwise in omega. Matches
Delta U_i = U_{i+1} - U_i (l.764-773); the index typing excludes i = N.

Witness: —
Verdict: faithful
Coverage (recorded with the verdict): every clause, in one Lean statement
Disagreements with the author's review (shown 2026-11-12T12:10:57Z): # Disagreements with the author's account: def:MVFBSDE.increment

None. The tool records no author review for this unit; the author's list of deviations
(audit/READINGS.md) describes this definition as I found it.
