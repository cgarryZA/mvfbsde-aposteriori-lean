### RSZ:appA:lemA2:orthogonality: RSZ:appA:lemA2:orthogonality
Pins: manuscript RSZ 2007.07731v3; project 594e7dcfeb16374b52c1e42d9fc5de93e519d5bf; source 3363e3853cdd9cbb9d4f409ed4d1ae6ae45ca025f386e38f4e135a2d485ab798
Reviewer: llm:claude-auditor-ae (model, claude-auditor-ae, self-declared); 2026-11-13T16:36:29Z; same model family as the author: unknown
Phase 1 specification (locked 2026-11-13T16:33:28Z):
Reviewer's own interpretation (pass 1, before any Lean was shown).

Proof of Lemma A.2: strong orthogonality of M and bar M to W (M W^* a martingale) gives E_i[Delta(dM)_i (dW_i)^*] = 0. My check: E_i[M_{i+1}W_{i+1}^*] = M_iW_i^* together with the martingale property of M and W gives E_i[Delta M Delta W^*] = 0; linear in M. Holds.

Comparison (verdict recorded 2026-11-13T16:34:46Z):
No Lean is linked to this step (review show: no declarations), so the verdict is on the printed step in its context, judged with the proof's earlier displays as premises.

Proof of Lemma A.2: strong orthogonality of M and bar M to W (M W^* a martingale) gives E_i[Delta(dM)_i (dW_i)^*] = 0. My check: E_i[M_{i+1}W_{i+1}^*] = M_iW_i^* together with the martingale property of M and W gives E_i[Delta M Delta W^*] = 0; linear in M. Holds.

Witness: —
Verdict: holds as printed
Disagreements with the author's review (shown 2026-11-13T16:35:15Z): None. The author's review stage shows no account of this step (no Lean linked, no route, no earlier step review); the only recorded items are source-region placement findings, which do not bear on whether the step holds.
