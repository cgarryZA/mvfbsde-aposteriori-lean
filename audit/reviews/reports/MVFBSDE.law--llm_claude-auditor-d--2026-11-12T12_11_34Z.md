### RSZ:assum:fbsde_discrete_exp, RSZ:def:MV-fbsde, RSZ:eq:MV-fbsde_exp, RSZ:eq:MV-fbsde_exp_lambda, RSZ:eq:Theta_bar_exp, RSZ:eq:error_law_exp, RSZ:intro:notation-P2-W2, RSZ:item:monotone_exp, RSZ:sec2:solution-notion: MVFBSDE.law
Pins: manuscript RSZ 2007.07731v3; project 0e7b15c8643cb54f8926872c12acf0091a3aaf49; hash abd11eb6a8c622c952804b6ffb020596 (pl-fp-v1:688344a19d2dc88c67aea8b9df094afa1fc05d99a6737938794d703473ed60bd); source source=RSZ:intro:notation-P2-W2@012eb4782f0114c4a3355560120cb1ad6166e834b6356bcdd30eec93d727f152
Reviewer: llm:claude-auditor-d (model, claude-auditor-d, self-declared); 2026-11-12T12:11:34Z; same model family as the author: unknown
Phase 1 specification (locked 2026-11-12T12:08:17Z):
# Reading (mine): the law P_U (def:MVFBSDE.law)

Passages: l.809-831 and every P_{Theta_i}, P_{X_N}, P_{Theta hat} in (2.1), (2.3), (H.1), the
estimator. (The definition "P_U is the law of U" is a commented-out line, l.862, but the
notation is used throughout.)
- Object: for a random variable U : Omega -> E (E = R^n or the triple space), P_U = P o U^{-1},
  the pushforward (image) measure on the Borel sets of E.
- Domain: U measurable (in fact in L^2, so P_U in P_2). For the triple, P_Theta is regarded as
  an element of P_2(R^{n+m+md}): the law of the triple in the triple space.
- Edge: Lean's Measure.map gives 0 for a non-measurable (non-a.e.-measurable) U; harmless where
  measurability holds.

Comparison (verdict recorded 2026-11-12T12:10:49Z):
# Comparison: def:MVFBSDE.law

Verdict: faithful.

Lean: `law P X := P.map X`, the pushforward measure on E. Matches P_X = P o X^{-1}. For a
non-a.e.-measurable X Lean gives 0; the paper only forms laws of measurable (L^2) variables.
For a triple-valued X the law lives on Triple n m d, isometric to R^{n+m+md} (unit Triple).

Witness: —
Verdict: faithful
Coverage (recorded with the verdict): every clause, in one Lean statement
Disagreements with the author's review (shown 2026-11-12T12:10:59Z): # Disagreements with the author's account: def:MVFBSDE.law

None. The tool records no author review for this unit; the author's list of deviations
(audit/READINGS.md) describes this definition as I found it.
