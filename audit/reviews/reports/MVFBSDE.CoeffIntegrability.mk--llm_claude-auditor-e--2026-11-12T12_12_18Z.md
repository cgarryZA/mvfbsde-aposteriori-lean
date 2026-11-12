### RSZ:assum:fbsde_discrete_exp, RSZ:item:integrable_exp: MVFBSDE.CoeffIntegrability.mk
Pins: manuscript RSZ 2007.07731v3; project 0e7b15c8643cb54f8926872c12acf0091a3aaf49; hash cc923de3db9a13ed0000000000000000 (pl-fp-v1:7d20f6593c52d3d6b8f369df9f33af2bf1dacacb03d2a1698ed7851e25be5fc5); source —
Reviewer: llm:claude-auditor-e (model, claude-auditor-e, self-declared); 2026-11-12T12:12:18Z; same model family as the author: unknown
Phase 1 specification (locked 2026-11-12T12:08:11Z):
Unit CoeffIntegrability.mk: the constructor, read with the structure.

# Reading: integrability of the coefficients at zero, (H.1)(3) (my interpretation)

Passages: (H.1) preamble and (H.1)(3), line 1000-1009. (H.1)(3) states:
  xi_0 in L^2(F_0; R^n);
  b(.,.,0,delta_0) in M^2(0,T; R^n); sigma(.,.,0,delta_0) in M^2(0,T; R^{n x d});
  f(.,.,0,delta_0) in M^2(0,T; R^m); g(.,0,delta_0) in L^2(F_T; R^m),
with delta_0 the Dirac mass at 0 (printed as in P_2(R^n x R^m x R^{m x d}); for g it must be
the Dirac mass at 0 in P_2(R^n), a typographical slip in the paper; the 0 in b(.,.,0,delta_0) is
the zero triple).
M^2(0,T; R^k): F-adapted R^k-valued "square integrable process": so (omega,t) -> b(omega,t,0,
delta_0) is adapted (b(.,t,0,delta_0) is F_t-measurable for every t in [0,T]) and square
integrable. "Square integrable" is not made precise: E int_0^T |U_t|^2 dt < infinity, or
sup_t E|U_t|^2 < infinity, or E|U_t|^2 < infinity for each t. For processes defined on [0,T]
these differ; on the grid times they agree. Progressive/joint measurability is not printed.
L^2(F_T; R^m): F_T-measurable and square integrable.
A unit named for the coefficients may exclude xi_0 (xi_0 is part of (H.1)(3) but not a
coefficient); if so, (H.1)(3) as printed is the coefficient part plus xi_0 in L^2(F_0).
Adaptedness enters here only at the point (0, delta_0).

Comparison (verdict recorded 2026-11-12T12:11:34Z):
Unit CoeffIntegrability.mk: the constructor, taking the four L² facts; judged with the predicate.

# Comparison: CoeffIntegrability

I read the declaration's source (MVFBSDE/Generator.lean, this structure only) and the one-line
definition of MemL2At it uses (MVFBSDE/Setting.lean) to see the σ-algebras:
MemL2At P m X = StronglyMeasurable[m] X ∧ MemLp X 2 P; the fields use m = 𝓕 t for b, σ, f at t
and m = 𝓕 T for g.
Lean: ∀ t ∈ [0,T], b(·,t,0,δ₀) ∈ L²(𝓕_t), σ(·,t,0,δ₀) ∈ L²(𝓕_t), f(·,t,0,δ₀) ∈ L²(𝓕_t), and
g(·,0,δ₀) ∈ L²(𝓕_T), δ₀ the Dirac mass at 0 of Triple (resp. of Vec n for g).
Paper (H.1)(3) without ξ₀: b, σ, f at (0, δ₀) in M²(0,T) (F-adapted square-integrable process),
g(·,0,δ₀) ∈ L²(F_T).
Matches: F_t-measurability at every t (the adaptedness in M²), F_T for g, Dirac at 0 on the right
spaces (the type forces δ₀ ∈ P(R^n) for g, which is what the printed text must mean; the paper's
δ₀ ∈ P_2(R^n×R^m×R^{m×d}) for g is a slip; not silently repaired here, recorded).
Representation choice (an interpretation, mine): "square integrable process" in M²(0,T) read as
E|U_t|² < ∞ at every t ∈ [0,T]. The paper leaves the norm of M² unstated. This is the reading
under which its discrete arguments work (they use E|b(t_i,0,δ₀)|² < ∞ at grid times); a
sup_t reading implies it; an integral-in-time reading E∫|U_t|²dt < ∞ would neither imply nor be
implied by it (it says nothing at single times). No joint (progressive) measurability in (ω,t)
is required; the paper does not print one.
ξ₀ is not part of this predicate (it is in IntegrabilityH1), consistent with the name.
Verdict: faithful with representation choices.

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
