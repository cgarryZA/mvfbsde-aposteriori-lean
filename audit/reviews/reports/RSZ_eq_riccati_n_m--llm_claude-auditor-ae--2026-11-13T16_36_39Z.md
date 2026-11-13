### RSZ:eq:riccati_n<m: RSZ:eq:riccati_n<m
Pins: manuscript RSZ 2007.07731v3; project 594e7dcfeb16374b52c1e42d9fc5de93e519d5bf; source f64ed214248e8a8785a11ba50fb4895638ea5fd94942b43a9f1a68fefa228dd5
Reviewer: llm:claude-auditor-ae (model, claude-auditor-ae, self-declared); 2026-11-13T16:36:39Z; same model family as the author: unknown
Phase 1 specification (locked 2026-11-13T16:33:37Z):
Reviewer's own interpretation (pass 1, before any Lean was shown).

Proof of Lemma 2.4, case m >= n: K = G^*G, P_N = K, P_i - P_{i+1} = (b2 K - b1 P_{i+1}P_i)tau; 'a straightforward inductive argument' gives P_i SPD and P_i = (I + b1 P_{i+1} tau)^{-1}(P_{i+1} + b2 K tau). My check: the formula is right. Symmetry of A^{-1}B (A = I + b1 tau P_{i+1}, B = P_{i+1} + b2 tau K) holds iff A and B commute, i.e. (when b1 b2 > 0) iff P_{i+1} commutes with K; the induction must carry 'P_i commutes with K' (true, as P_N = K and each step is a function of K), as in the n >= m case, but this strengthening is not mentioned.

Comparison (verdict recorded 2026-11-13T16:34:55Z):
No Lean is linked to this step (review show: no declarations), so the verdict is on the printed step in its context, judged with the proof's earlier displays as premises.

Proof of Lemma 2.4, case m >= n: K = G^*G, P_N = K, P_i - P_{i+1} = (b2 K - b1 P_{i+1}P_i)tau; 'a straightforward inductive argument' gives P_i SPD and P_i = (I + b1 P_{i+1} tau)^{-1}(P_{i+1} + b2 K tau). My check: the formula is right. Symmetry of A^{-1}B (A = I + b1 tau P_{i+1}, B = P_{i+1} + b2 tau K) holds iff A and B commute, i.e. (when b1 b2 > 0) iff P_{i+1} commutes with K; the induction must carry 'P_i commutes with K' (true, as P_N = K and each step is a function of K), as in the n >= m case, but this strengthening is not mentioned.

Witness: —
Verdict: holds, with a gap in the argument — The omitted argument: carry 'P_i commutes with K' in the induction (P_N = K does; if P_{i+1} is a function of K so is P_i). Without it the claimed symmetry fails in general: A^{-1}B with A = I + b1 tau P_{i+1}, B = P_{i+1} + b2 tau K is symmetric only if A and B commute. With it, A^{-1}B is a product of commuting SPD matrices, hence SPD, and the formula follows by solving the linear equation.

Disagreements with the author's review (shown 2026-11-13T16:35:43Z): None. The author's review stage shows no account of this step (no Lean linked, no route, no earlier step review); the only recorded items are source-region placement findings, which do not bear on whether the step holds.
