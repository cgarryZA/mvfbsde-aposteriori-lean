### RSZ:intro:W2-coupling-bound: MVFBSDE.PaperSpec.w2_coupling_bound
Pins: manuscript RSZ 2007.07731v3; project e397a21acb1b446b3b6725451124ad6e59cd8d1f; hash ed839d34f480cba14111f40329d67220 (pl-fp-v1:a97bd31b6ad3eec1f8754b250cddf55858d6901572f992730bd2db0e35f876f6); source source=RSZ:intro:W2-coupling-bound@349489e6e9475f9ae8a51c4a77681cb17aa36d341808d06762d1c8215d9f9f6e
Reviewer: llm:claude-auditor-h (model, claude-auditor-h, self-declared); 2026-11-12T12:36:20Z; same model family as the author: unknown
Phase 1 specification (locked 2026-11-12T12:31:22Z):
# Reading: spec:MVFBSDE.PaperSpec.w2_coupling_bound (Introduction, notation, line 827), my interpretation

Context (lines ~800-830): P_2(R^n) is the set of probability measures on R^n with finite second
moment, with W_2(mu1,mu2) = inf over couplings nu in Pi(mu1,mu2) of (int |x-y|^2 dnu)^{1/2};
Pi(mu1,mu2) = probability measures on R^n x R^n with marginals mu1 (first) and mu2 (second).

Claim: for every n in N (positive integer), every mu1, mu2 in P_2(R^n), and every pair of
R^n-valued random vectors X1, X2 defined on one probability space (the paper's (Omega,F,P), or
any probability space: "random vectors" leaves it open; the broader reading, any probability
space, is what the argument gives) with Law(X1) = mu1 and Law(X2) = mu2:
  W_2(mu1,mu2)^2 <= E[|X1 - X2|^2].

- |.| Euclidean norm. X1, X2 measurable. E|X1-X2|^2 is finite since both have finite second
  moments; a formal statement may phrase it as a real expectation or an extended one.
- The content is: the joint law of (X1,X2) is a coupling, so the infimum is at most its cost.
  The square: W_2^2 = inf of int |x-y|^2 dnu (squaring commutes with the inf of nonnegatives).
- Edge cases: n >= 1 in the paper; allowing n = 0 is harmless (trivial). If a Lean W_2 is
  defined through a totalised operation (sInf of an empty set, a real integral of a
  non-integrable function, sqrt of a negative), check that on P_2 it coincides with the paper's;
  if the Lean statement does not require mu1, mu2 in P_2 it is broader (fine if still true and
  the definition matches on P_2).
- Vacuity check: the hypotheses are satisfiable (e.g. X1 = X2 with any law in P_2).

Comparison (verdict recorded 2026-11-12T12:35:26Z):
# Comparison: spec:MVFBSDE.PaperSpec.w2_coupling_bound (Introduction, line 827)

Lean: for all n : N, mu1, mu2 in P2 (Vec n), every probability space (Omega : Type, P), every
measurable X1, X2 : Omega -> Vec n with law P X1 = mu1, law P X2 = mu2:
wasserstein2 mu1 mu2 ^ 2 <= meanSq P (X1 - X2).

Definitions followed: P2 = probability measures with lintegral ||x||^2 < infinity (finite second
moment); couplings = probability measures on E x E with map fst = mu, map snd = nu (the paper's
Pi); wasserstein2 = inf over couplings of (lintegral ||x-y||^2)^(1/2) in [0, infinity], where
the source text shows the exponent is the real number 1/2 (`(1 / 2 : R)`, rpow), not a natural
number (the elaborated text printed by `show` hides this type; I checked the lean_source field);
law = Measure.map; meanSq = lintegral of ||U||^2; Vec n = EuclideanSpace R (Fin n).

Matches: the quantifiers (n, mu1, mu2, then any pair of random vectors with these laws), the
definition of W_2 and of couplings, the square, the Euclidean norm, the conclusion.

Representation choices (harmless): values in [0, infinity] (ENNReal) for W_2 and E|X1-X2|^2:
on P2 both are finite and agree with the paper's reals; n = 0 allowed (trivial); the
probability space is arbitrary (Omega : Type) rather than the paper's fixed one (broader in a
harmless way: the paper's space is an instance); measurability of X1, X2 stated explicitly
(the paper's "random vectors").

Vacuity: hypotheses satisfiable (X1 = X2 with any law in P2). Verdict: faithful with
representation choices.

Witness: —
Verdict: faithful with representation choices — Representation choices:
1. W_2 and the second moment take values in [0, infinity]: on P2 they are finite and equal to
   the paper's real quantities, so the inequality is the same.
2. n ranges over all of N, including 0: the case n = 0 is trivial and adds nothing false.
3. The random vectors live on any probability space (Omega : Type): the paper's space is an
   instance, so the Lean statement implies the printed one.
4. Measurability of X1, X2 is an explicit hypothesis: it is what "random vector" means.

Coverage (recorded with the verdict): every clause, in one Lean statement
Disagreements with the author's review (shown 2026-11-12T12:35:47Z): None. The author's account (READINGS row 8) matches my comparison. One remark for the tool, not
the author: the elaborated text `show` prints, `^ (1 / 2)`, hides that the exponent is the real
1/2; only the source text shows it.
