### RSZ:sec4:thm42-step-reduction: RSZ:sec4:thm42-step-reduction
Pins: manuscript RSZ 2007.07731v3; project 594e7dcfeb16374b52c1e42d9fc5de93e519d5bf; source 04ddbbc793dc8ab3111c849ef283322923bcc2e706f17ac5ddc128b01ec013c6
Reviewer: llm:claude-auditor-ad (model, claude-auditor-ad, self-declared); 2026-11-13T16:33:33Z; same model family as the author: unknown
Phase 1 specification (locked 2026-11-13T16:29:46Z):
# Reading of step:RSZ:sec4:thm42-step-reduction (my interpretation)

Context (my reading). Section 4: W a d-dimensional Brownian motion, F the augmented filtration of W and F_0; (H.1) and (H.2) (modulus omega-bar, l.2418-2429); (X,Y,Z) the solution of the continuous MV-FBSDE (1.1); err (4.2) l.2486-2512 (max over i<N and t in [t_i,t_{i+1}] of E|X_t - hatX_i|^2 + E|Y_t - hatY_i|^2, plus sum of E int |Z_t - hatZ_i|^2 dt; note: hatX_N, hatY_N never enter err), err_pi (4.3) (max over i in {0..N}, so it includes hatX_N, hatY_N; with barZ_i = (1/tau) E_i int Z), R_pi (4.4'), Theorem 4.2 (l.2725-2771) with (4.4) err <= C(om^2 + R + E_pi) and (4.5) E_pi <= C(om^2 + R + err), both also with err_pi. hat-triple in S^0_N.

Passage l.2791-2793. Claim: it suffices to prove (4.4) for err_pi and (4.5) for err.
Check: (4.4) for err from (4.4) for err_pi and the triangle; (4.5) for err_pi from (4.5) for err
and err <= 2(err_pi + R). So the four inequalities follow from the two named. The inference is
valid. Whether (4.5) for err is true is not decided here (see summarize: I expect it false since
err ignores hatX_N, hatY_N).
My expected judgment: holds as printed (as an implication).

Comparison (verdict recorded 2026-11-13T16:32:12Z):
No Lean is linked to this step; the verdict is on the printed step in its context (arXiv v3).

As an implication it holds: (4.4) for err follows from (4.4) for
err_pi and the triangle step; (4.5) for err_pi follows from (4.5) for err and err <= 2(err_pi +
R_pi). Note: the target '(4.5) for err' is itself false (see thm42-step-summarize), so the
reduction reduces to a false claim; the right reduction is to (4.4) and (4.5) for err_pi.

Witness: —
Verdict: holds as printed
Disagreements with the author's review (shown 2026-11-13T16:32:40Z): None. The author stage records no account, review or correspondence for this step (no Lean is linked; scope proof-step). audit/READINGS.md row 53 agrees: hatX_N, hatY_N never enter ERR, which is why the bound of the estimator by ERR fails.
