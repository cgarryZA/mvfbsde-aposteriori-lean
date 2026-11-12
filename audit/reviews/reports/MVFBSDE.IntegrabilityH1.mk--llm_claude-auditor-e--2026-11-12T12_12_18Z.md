### RSZ:assum:fbsde_discrete_exp, RSZ:item:integrable_exp: MVFBSDE.IntegrabilityH1.mk
Pins: manuscript RSZ 2007.07731v3; project 0e7b15c8643cb54f8926872c12acf0091a3aaf49; hash 8b9d0b52b7aedaf70000000000000000 (pl-fp-v1:32b5949616479eb2bc2aa231008391bb900d392dfcd9424c22b72c47b960c96f); source —
Reviewer: llm:claude-auditor-e (model, claude-auditor-e, self-declared); 2026-11-12T12:12:18Z; same model family as the author: unknown
Phase 1 specification (locked 2026-11-12T12:08:11Z):
Unit IntegrabilityH1.mk: the constructor, read with the structure.

# Reading: integrability condition (H.1)(3) in full (my interpretation)

As in the coefficient-integrability reading, plus the initial condition: (H.1)(3) requires
  (i) xi_0 in L^2(F_0; R^n): F_0-measurable, E|xi_0|^2 < infinity;
  (ii) b(.,.,0,delta_0) in M^2(0,T;R^n), sigma(.,.,0,delta_0) in M^2(0,T;R^{n x d}),
       f(.,.,0,delta_0) in M^2(0,T;R^m): F-adapted, square integrable processes on [0,T];
  (iii) g(.,0,delta_0) in L^2(F_T;R^m), with delta_0 the Dirac mass at 0 of R^n for g (the paper
       prints the measure on R^n x R^m x R^{m x d}, a slip).
Sigma-algebras: F_0 for xi_0, F_t for the coefficient at time t, F_T for g. "Square integrable
process" left imprecise (see that reading); at grid times all readings agree. Nothing about
progressive measurability. xi_0 is the initial condition of (2.1).

Comparison (verdict recorded 2026-11-12T12:11:35Z):
Unit IntegrabilityH1.mk: the constructor, taking init and coeff; judged with the predicate.

# Comparison: IntegrabilityH1 (fields init, coeff)

Lean: init : MemL2At P (𝓕 0) ξ₀ (I read the source of this structure and of MemL2At: it is
StronglyMeasurable[𝓕 0] ξ₀ ∧ MemLp ξ₀ 2 P), and coeff : CoeffIntegrability P 𝓕 T gen.
Paper (H.1)(3): ξ₀ ∈ L²(F_0; R^n) and the coefficient conditions.
Matches: ξ₀'s σ-algebra is F_0, square integrable; the coefficient part as in the comparison of
CoeffIntegrability (same representation choice for M², same δ₀ for g).
Verdict: faithful with representation choices (those of CoeffIntegrability).

Witness: —
Verdict: faithful with representation choices — 1. M²(0,T; R^k) membership read as: adapted (U_t F_t-strongly measurable for every t ∈ [0,T])
   and E|U_t|² < ∞ for every t ∈ [0,T]. The paper does not define the norm of M²; this reading
   is the one its discrete-time arguments use (values at grid times), and only grid-time values
   of the generator enter the paper's discrete results. Under a time-integral reading of M² the
   two conditions are incomparable at individual times; a reviewer who takes that reading
   should treat this as a choice of interpretation, not an equivalence.
2. δ₀ for g is the Dirac mass at 0 of R^n (the printed δ₀ on the triple space cannot be an
   argument of g); for b, σ, f it is the Dirac mass at 0 of the triple space, as printed.
3. StronglyMeasurable for an F_t-measurable random vector: equivalent for finite-dimensional
   real vector spaces.

Coverage (recorded with the verdict): every clause, in one Lean statement
Disagreements with the author's review (shown 2026-11-12T12:11:46Z): on classification only: READINGS.md row 18 lists the pointwise-in-t reading of M² as a deviation (D); I recorded it as a representation choice of an undefined phrase. We agree on the content. I add that under a time-integral reading of M² the Lean condition and the printed one are incomparable at single times, so the choice is an interpretation, not an equivalence; and that the paper's δ₀ for g (printed on the triple space) is a slip the Lean resolves by type.
