### RSZ:sec3:rel-to-estimator: RSZ:sec3:rel-to-estimator
Pins: manuscript RSZ 2007.07731v3; project 594e7dcfeb16374b52c1e42d9fc5de93e519d5bf; source 7960cf28014991e6442c826005825aed0009558fa0c69cc65724db7d8e6dc95e
Reviewer: llm:claude-auditor-ad (model, claude-auditor-ad, self-declared); 2026-11-13T16:33:32Z; same model family as the author: unknown
Phase 1 specification (locked 2026-11-13T16:29:43Z):
# Reading of step:RSZ:sec3:rel-to-estimator (my interpretation)

Context (my reading). Proof of Theorem 3.3 (reliability, l.2095-2353) under (H.1); N >= N0 of Prop. 2.1; hat-tuple in S_N arbitrary; bar-tuple (3.3) (l.2054-2070): barZ = hatZ, barM = hatM, barX_0 = hatX_0, barY_0 = hatY_0, increments of barX, barY given by the coefficients evaluated at hatTheta. (3.4) (l.2072-2088) rewrites E_pi through the bar-tuple; as printed its last term lacks the expectation sign.

Passage l.2289-2295. Claim: the last line (<= C E_pi) used the equivalent form (3.4).
Check: (3.4) holds: hatX_{i+1} - barX_{i+1} is the third residual, hatY_{i+1} - barY_{i+1} the
fourth (hatM_0 = 0). As printed (3.4)'s last term lacks the expectation (a random variable
inside a deterministic identity): typesetting slip. The last line also needs Lipschitz of g
(for g(barX_N) - g(hatX_N)), not cited in this sentence but cited before ('Lipschitz continuity
of the generator').
My expected judgment: holds, with a gap (the missing expectation in (3.4); the Lipschitz use).

Comparison (verdict recorded 2026-11-13T16:32:12Z):
No Lean is linked to this step; the verdict is on the printed step in its context (arXiv v3).

(3.4) is a correct rewriting of E_pi (hatX_{i+1} - barX_{i+1} and
hatY_{i+1} - barY_{i+1} are the two residuals, using hatM_0 = 0), and with it the last line holds.

Gap (typesetting and citation, not mathematics): (3.4) as printed lacks the expectation in its
last term, so read literally it equates a number with a random variable; read with E it is right.
The last line also uses Lipschitz continuity of g to bound E|g(barX_N) - g(hatX_N)|^2, which this
sentence does not cite (the earlier 'Lipschitz continuity of the generator' covers it).

Witness: —
Verdict: holds, with a gap in the argument — Gap (typesetting and citation, not mathematics): (3.4) as printed lacks the expectation in its
last term, so read literally it equates a number with a random variable; read with E it is right.
The last line also uses Lipschitz continuity of g to bound E|g(barX_N) - g(hatX_N)|^2, which this
sentence does not cite (the earlier 'Lipschitz continuity of the generator' covers it).

Disagreements with the author's review (shown 2026-11-13T16:32:38Z): None. The author stage records no account, review or correspondence for this step (no Lean is linked; scope proof-step). audit/READINGS.md does not mention the missing expectation sign in (3.4) / the residual identity; not a disagreement.
