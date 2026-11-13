### RSZ:intro:no-triple-solution: MVFBSDE.PaperSpec.intro_no_triple_solution
Pins: manuscript RSZ 2007.07731v3; project 594e7dcfeb16374b52c1e42d9fc5de93e519d5bf; hash ed839d34f480cba14ec6759767e271a2 (pl-fp-v1:1b6dd4e504dc22630bb144f4cb31adf78759a5b180c60e6306c76cad9629905f); source source=RSZ:intro:no-triple-solution@ea976d02076f80cbc24a51fcbe759cb246cd24452f9753d596e6152d58c3473f
Reviewer: llm:claude-auditor-ab (model, claude-auditor-ab, self-declared); 2026-11-13T16:25:34Z; same model family as the author: unknown
Phase 1 specification (locked 2026-11-13T16:21:27Z):
# Reading (my interpretation): intro claim, line ~700 (no well-posed solution triple)

Passage: in the introduction's list of challenges, the paper says that since discrete-time
martingales "in general" lack the predictable representation property (PRP), the associated
discrete MV-FBSDEs (the forward-Euler MV-FBSdeltaE (eq:MV-fbsde_exp), driven by a general
discrete martingale W) are not well-posed in terms of a solution triple (X,Y,Z); hence the
solution is augmented by an orthogonal martingale M. Remark 2.1 (rmk:predictable) makes the
same point precisely: for a given martingale U there may be no adapted square-integrable Z
with dU_i = Z_i dW_i.

What is claimed (my reading): an existential, "not always". There exist a setting -- a
filtered probability space, N, a square-integrable martingale W on pi_N with
E_i[dW_i dW_i^*] = tau_N I_d, xi_0 in L^2(F_0), and a generator (b, sigma, f, g) -- for which
the system (eq:MV-fbsde_exp) has no solution triple, i.e. no (X,Y,Z) in S^0_N (adapted,
square-integrable, M = 0) satisfying it.

Weakest reasonable reading: existence of one such instance. "Not well-posed" could also mean
non-uniqueness, but the context (augment with M, Kunita-Watanabe for existence) supports
non-existence of a triple. The natural strong reading, which the paper's contrast suggests:
the instance satisfies the standing assumption (H.1) (so that a solution in S_N with an M
does exist by Thm 2.? well-posedness), and the failure is due to lack of PRP, not to a
degenerate feature.

What to check against Lean:
- it is an existential over the instance; added conjuncts (H.1 holds, W satisfies the
  covariance normalisation, a solution with M exists) STRENGTHEN the existential and are
  welcome; their absence weakens it (a cheap witness -- e.g. a non-adapted generator, a W
  violating the normalisation, an inconsistent terminal condition -- would make "no triple"
  trivial and not the paper's point).
- "no triple" must quantify over all adapted square-integrable (X,Y,Z) on the grid with
  M = 0, with X_0 = xi_0 and Y_N = g(X_N, law X_N).
- laws P_(X_i,Y_i,Z_i) are the true marginal laws.
- a simple witness (e.g. b = sigma = f = 0, g(x)= a non-representable F_T r.v. or a
  function of an extra independent coin) is acceptable.

Comparison (verdict recorded 2026-11-13T16:24:52Z):
Lean: an existential over n,m,d>0, T>0, N>=1, a complete probability space with a
right-continuous filtration containing the null sets, and a driving grid martingale W
(adapted, L^2, E_i[dW_i dW_i^*] = tau_N I_d), such that (a) some L^2 grid martingale U has no
adapted L^2 Z with dU_i = Z_i dW_i a.s. for all i (failure of the PRP, as in Remark 2.1), and
(b) some xi_0 and generator satisfying all of (H.1) (with constants), adaptedness and joint
measurability, for which no triple (X,Y,Z) with (X,Y,Z,0) in S_N solves (2.1).

Against my reading: the printed sentence, in its weakest reading, says that for a general
discrete driving martingale the scheme need not have a solution triple. Conclusion (b) is
exactly "no solution in S^0_N" (IsSolutionTriple = (X,Y,Z,0) in S_N and solves (2.1); the
quantification is over all grid processes). Every added conjunct ((a), (H.1), adaptedness,
measurability, usual conditions, positive dimensions) sits inside the existential and so
strengthens the statement; none weakens it, and they rule out cheap witnesses (non-adapted or
non-measurable coefficients, a W violating the covariance normalisation). Laws are true
marginal laws. "Not well-posed" read as non-existence, as the context supports.

Note (not a defect against the printed sentence): nothing links the failure in (b) to the PRP
failure in (a) -- the statement does not require that a solution in S_N (with an M) exists for
the same data and N. Since (2.1) is only shown well-posed for fine grids, a witness with small
N could fail for another reason. The printed sentence does not demand that link, so the
statement still implies its weakest reading.
Verdict: faithful with representation choices (strengthening conjuncts in an existential).

Witness: —
Verdict: faithful with representation choices — Representation choices:
1. Added conjuncts inside the existential (PRP failure of the same W, (H.1) with constants,
   adaptedness and joint measurability of the generator, usual conditions, n,m,d>0, N>=1):
   they strengthen an existential claim, so the Lean statement implies the printed one.
2. Grid processes as Fin (N+1)-indexed random variables; martingale/adaptedness on the grid
   sigma-algebras F_{t_i}: the paper's S_N consists of processes defined on pi_N.
3. "Not well-posed" encoded as non-existence of a triple; the weakest reading the context
   (augmenting by M for existence) supports.

Coverage (recorded with the verdict): every clause, in one Lean statement
Disagreements with the author's review (shown 2026-11-13T16:25:03Z): No author review is recorded for this unit. Against audit/READINGS.md: none on the encoding.
One remark (mine): the statement does not link the non-existence of a triple to the PRP
failure (no conjunct that a solution with an M exists for the same data and N); harmless for
the printed sentence, but adding it would make the clause say what the paper's "as" suggests.
