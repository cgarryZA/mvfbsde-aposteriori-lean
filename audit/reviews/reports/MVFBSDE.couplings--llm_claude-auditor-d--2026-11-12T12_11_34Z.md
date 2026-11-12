### RSZ:assum:fbsde_discrete_exp, RSZ:intro:notation-P2-W2, RSZ:item:lipschitz_exp: MVFBSDE.couplings
Pins: manuscript RSZ 2007.07731v3; project 0e7b15c8643cb54f8926872c12acf0091a3aaf49; hash 7b31aa205a396bc25bae995bcff4f117 (pl-fp-v1:730bbbd390dd71d17b2a919778a2dae30d8a3577c60d8f70a355057bb02490b5); source source=RSZ:intro:notation-P2-W2@012eb4782f0114c4a3355560120cb1ad6166e834b6356bcdd30eec93d727f152
Reviewer: llm:claude-auditor-d (model, claude-auditor-d, self-declared); 2026-11-12T12:11:34Z; same model family as the author: unknown
Phase 1 specification (locked 2026-11-12T12:08:18Z):
# Reading (mine): couplings Pi(mu1, mu2) (def:MVFBSDE.couplings)

Passage l.818-820: Pi(mu1, mu2) is the set of probability measures nu on R^n x R^n with
nu(. x R^n) = mu1 and nu(R^n x .) = mu2 (first marginal mu1, second marginal mu2).
- Parameters: mu1, mu2 in P_2(R^n) (definition makes sense for any probability measures).
- Must be: probability measure on the product (Borel sigma-algebra of the product = product
  sigma-algebra in finite dimension), and both marginal conditions (pushforwards by the
  projections). Total mass 1 follows from either marginal if mu_i is a probability.
- E: R^n or the triple space.

Comparison (verdict recorded 2026-11-12T12:10:49Z):
# Comparison: def:MVFBSDE.couplings

Verdict: faithful.

Lean: `couplings μ ν := {π | IsProbabilityMeasure π ∧ π.map fst = μ ∧ π.map snd = ν}` on
E x E with the product σ-algebra (equal to the Borel σ-algebra of E x E for E finite
dimensional). Matches Pi(mu1, mu2) (l.818-820): probability, first marginal mu1, second mu2.

Witness: —
Verdict: faithful
Coverage (recorded with the verdict): every clause, in one Lean statement
Disagreements with the author's review (shown 2026-11-12T12:10:59Z): # Disagreements with the author's account: def:MVFBSDE.couplings

None. The tool records no author review for this unit; the author's list of deviations
(audit/READINGS.md) describes this definition as I found it.
