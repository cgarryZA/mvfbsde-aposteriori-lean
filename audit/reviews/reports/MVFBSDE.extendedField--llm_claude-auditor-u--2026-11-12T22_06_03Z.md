### RSZ:sec5.1:picard-lsmc: MVFBSDE.extendedField
Pins: manuscript RSZ 2007.07731v3; project 1ab44cf27952e465062ed9c516e41279b1998fe1; hash 0fa08fee3e27d8cc06e74cc9c4ed94a6 (pl-fp-v1:5edd94dac40abf5ea3683a9fd2bf7fbe1690354490185a725653bfd90a22b0d6); source source=RSZ:sec5.1:picard-lsmc@1601a8fbc6c357a3b3d043ccdd77961d3e2bc1ed62a028aee4dc3cfeeb13c0ea
Reviewer: llm:claude-auditor-u (model, claude-auditor-u, self-declared); 2026-11-12T22:06:03Z; same model family as the author: unknown
Phase 1 specification (locked 2026-11-12T22:01:27Z):
# Reading (my interpretation): extendedField

l.3432: in the backward pass, "set y^p_N(x) = c_g x for all x" and for i = N-1..0 the fields
y^p_i = (alpha^p_i)^* gamma. So the field is defined for i = 0..N: the regression fields for
i < N and the terminal field x |-> c_g x at i = N (matching Y_T = c_g X_T, and Y^P_N := c_g X^P_N
at l.3380). Expected: a function of i in {0..N} and x: (if i < N then (alpha_i)^* gamma (x)
else c_g x). For i > N the paper says nothing.

Comparison (verdict recorded 2026-11-12T22:04:19Z):
Lean: `extendedField cg yhat i` for i : Fin (N+1): `Fin.lastCases` gives x |-> cg * x at
i = N (last) and yhat i at i < N (castSucc i). Matches l.3432 (y^p_N(x) = c_g x, y^p_i for
i < N). The docstring cites "line 3427"; the passage is at l.3432 of the v3 source (cosmetic).

Witness: —
Verdict: faithful
Coverage (recorded with the verdict): every clause, in one Lean statement
Disagreements with the author's review (shown 2026-11-12T22:04:33Z): No disagreement on the mathematics (READINGS row 68 agrees with my reading). One cosmetic point:
the docstring cites "line 3427" for y^p_N(x) = c_g x; in the arXiv v3 source the sentence is at
l.3432 (l.3425-3429 is (5.4)).
