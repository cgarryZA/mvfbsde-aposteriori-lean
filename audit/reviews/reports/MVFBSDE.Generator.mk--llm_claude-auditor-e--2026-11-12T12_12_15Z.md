### RSZ:assum:fbsde_discrete_exp, RSZ:def:MV-fbsde, RSZ:eq:MV-fbsde_exp, RSZ:eq:MV-fbsde_exp_lambda, RSZ:eq:Theta_bar_exp, RSZ:eq:error_law_exp, RSZ:item:integrable_exp, RSZ:item:lipschitz_exp, RSZ:item:monotone_exp, RSZ:sec2:H1-measurable, RSZ:sec2:random-coefficients, RSZ:sec2:solution-notion: MVFBSDE.Generator.mk
Pins: manuscript RSZ 2007.07731v3; project 0e7b15c8643cb54f8926872c12acf0091a3aaf49; hash 8b49af26c8c738f70000000000000000 (pl-fp-v1:2d1389e8e415fd8467801193a6500de76c99ceb1ae2a0c11f2cd9551380f3b30); source —
Reviewer: llm:claude-auditor-e (model, claude-auditor-e, self-declared); 2026-11-12T12:12:15Z; same model family as the author: unknown
Phase 1 specification (locked 2026-11-12T12:08:08Z):
Unit Generator.mk: the constructor of the generator structure, read with the structure: it takes the four functions (b, sigma, f, g) with the domains below and returns the generator.

# Reading: the generator (b, sigma, f, g) (my interpretation)

Passages: preamble of (H.1) (line 919-929), the sentence after (2.1) (line 858: "possibly random"
functions "with appropriate dimensions"), and its uses in (2.1), (2.3), Definition 2.1, the
error estimator (line 1535) and the auxiliary scheme (line 2048).

Setting: n, m, d positive integers (\sN = \mathbb N; the paper's N is evidently {1,2,...}, the
dimensions of Euclidean spaces), T > 0, a complete probability space (Omega, F, P) with a
filtration (complete, right-continuous; only relevant for the integrability/adaptedness parts).

Object: a 4-tuple of functions
- b : Omega x [0,T] x R^n x R^m x R^{m x d} x P_2(R^{n+m+md}) -> R^n
- sigma : same domain -> R^{n x d}
- f : same domain -> R^m
- g : Omega x R^n x P_2(R^n) -> R^m.
Conventions: R^n x R^m x R^{m x d} is identified with R^{n+m+md} (the measure argument is a law
of the triple Theta = (X,Y,Z)), with the Euclidean inner product <theta1,theta2> = <x1,x2> +
<y1,y2> + tr(z1^* z2); the matrix norm is Frobenius. P_2 is the set of probability measures
with finite second moment, with the 2-Wasserstein distance.
The time argument ranges over the whole interval [0,T] (not only grid times), although every use
in the scheme evaluates at grid times t_i. g has no time argument. The functions are random
(depend on omega) and in uses are evaluated as b(omega, t_i, Theta_i(omega), P_{Theta_i}).
The structure itself carries no conditions; "measurable" and (H.1)(1)-(3) are separate.

What a Lean counterpart may do harmlessly (my view): represent the measure argument by a type of
all (probability) measures on the product, provided the conditions that use it restrict to P_2
(or the values off P_2 never matter); represent R^{m x d} by matrices or by Euclidean space with
the Frobenius norm. Restricting the time argument to grid points, or dropping omega, or fixing T
would differ from the printed object; restricting to grid times is at most a representation
choice if every passage using the generator only evaluates at grid times (they do, in the
passages listed), but the conditions (H.1)(1),(2) are quantified over all t in [0,T].
Open: whether N includes 0 (I read n,m,d >= 1).

Comparison (verdict recorded 2026-11-12T12:11:31Z):
Unit Generator.mk: the constructor, taking (b, σ, f, g) with the field types below; judged with the structure.

# Comparison: Generator (structure with fields b, σ, f, g)

Lean: a structure over Ω and n m d : ℕ with fields
b : Ω → ℝ → Triple n m d → Measure (Triple n m d) → Vec n, σ : same → Mat n d,
f : same → Vec m, g : Ω → Vec n → Measure (Vec n) → Vec m.
Triple n m d is EuclideanSpace over Fin n ⊕ Fin m ⊕ (Fin m × Fin d) (so |θ|² = |x|²+|y|²+|z|²_F,
the paper's inner product); Vec k = EuclideanSpace ℝ (Fin k); Mat k l = EuclideanSpace over
Fin k × Fin l (trace inner product, Frobenius norm).
Matches: four random coefficients, the right arguments in the right order, codomains R^n,
R^{n×d}, R^m, R^m; g has no time argument; the law argument of b, σ, f is a law on the triple
space and that of g a law on R^n; no conditions are attached (they are separate predicates).
Differences, all representation choices: time argument in ℝ rather than [0,T] (every predicate
restricts to Set.Icc 0 T); law argument ranges over all measures rather than P_2 (every predicate
restricts to P2, and the uses evaluate at laws of square-integrable variables); n, m, d may be 0
(the paper's are positive; a degenerate extra case of a type, not a weakening of a condition).
Verdict: faithful with representation choices.

Witness: —
Verdict: faithful with representation choices — Representation choices:
1. Time argument of b, σ, f in ℝ instead of [0,T]: harmless, every condition on the generator
   (IsMeasurable, MonotonicityH1, LipschitzH1, CoeffIntegrability) quantifies over Set.Icc 0 T,
   and values outside are never used.
2. Law argument in Measure (all measures) instead of P_2: harmless, conditions restrict to P2,
   and the scheme evaluates at laws of L² variables (in P2 for a probability measure P).
3. R^n × R^m × R^{m×d} as one EuclideanSpace over a sum index type and R^{k×l} as EuclideanSpace
   over index pairs: the norms and inner products are exactly the paper's (Euclidean, trace).
4. n, m, d : ℕ allow 0: an extra degenerate instance of a type, no printed case lost.

Coverage (recorded with the verdict): every clause, in one Lean statement
Disagreements with the author's review (shown 2026-11-12T12:11:43Z): none. No author review was recorded for this unit; audit/READINGS.md row 11 gives the same account (time in ℝ, laws over all measures, every condition restricted to [0,T] and P_2).
