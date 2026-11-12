### RSZ:cor:deep_bsde, RSZ:sec4:deep-bsde-loss, RSZ:sec4:rmk43-euler, RSZ:sec4:rmk43-loss: MVFBSDE.Trial.Admissible
Pins: manuscript RSZ 2007.07731v3; project 8c8032656b61bf00ba4e3bd6100d43a1bb14d7df; hash 4e6fc93c4dbd89c90000000000000000 (pl-fp-v1:9741ee94a16d6b277af15c9db7d8a739a47d4c6beb8a3caa1ac8b1095f7f0a25); source source=RSZ:sec4:deep-bsde-loss@78afa4738755638ec85f816fc8fb6882d45caa8c34b7c57c4565488d3a404a70
Reviewer: llm:claude-auditor-o (model, claude-auditor-o, self-declared); 2026-11-12T17:57:39Z; same model family as the author: unknown
Phase 1 specification (locked 2026-11-12T17:56:22Z):
# Reading: the trial functions of the Deep BSDE Solver (Section 4, Corollary 4.3, Remark 4.3)

My interpretation of arXiv v3, lines 3020-3160 (with notation from lines 750-760).

## The object

For a grid size N (with N_{<N} = {0, ..., N-1}), a trial element is a tuple
(y_0, {z_i}_{i in N_{<N}}) where
- y_0 : R^n -> R^m is a (Borel) measurable function;
- z_i : R^n -> R^{m x d}, for each i = 0, ..., N-1, is a measurable function.

The trial space C = Y x prod_{i=0}^{N-1} Z_i, where Y is a "parametric family" of measurable
functions R^n -> R^m and each Z_i a parametric family of measurable functions R^n -> R^{m x d}.
The paper gives "parametric" no mathematical content anywhere; I read C as an arbitrary set of
such tuples that is a product of per-index sets. Nothing in the corollary uses the product
structure or parametrisation; it holds for each element of C separately.

"Admissible", in the corollary's hypothesis: "the functions in C are of linear growth". I read
this as: every y_0 in Y and every z_i in Z_i satisfies |h(x)| <= K (1 + |x|) for all x, with a
constant K that may depend on the function (and on i). The paper does not say whether K is
uniform over C; the proof (line 3132) uses linear growth only to place the scheme's output in
S_N^0 (square integrability, adaptedness), for which a per-function constant suffices, and the
corollary's constant C does not visibly depend on K. So the weakest reading, per-function
constant, is the one the text supports; a uniform constant would be a stronger hypothesis.
Norms: Euclidean on R^n, R^m; Frobenius (trace inner product, line 785ff) on R^{m x d}. Since
all norms are equivalent on finite-dimensional spaces, the choice of norm does not change the
class of linear-growth functions (only K).

The measurability is a property of functions on Euclidean space (Borel), not relative to a
filtration; adaptedness of hat X, hat Y, hat Z comes from the scheme (eq:deep_fbsde_exp), not
from the trial functions.

## What a Lean definition should contain (my checklist)
- parameters n, m, d, N (or a grid);
- y_0 : R^n -> R^m measurable;
- z : Fin N (or indices < N) -> (R^n -> R^{m x d}), each measurable;
- linear growth of y_0 and of every z_i, with existential constant (per function, or a
  single constant for the tuple, which is equivalent for a single finite tuple: take the max);
- no further conditions (no continuity, Lipschitz, boundedness, adaptedness).
Edge cases: N = 0 gives no z's (paper takes N large, harmless). Whether a single constant per
tuple or per function: equivalent for a fixed tuple of finitely many functions. Membership in a
specific family C is not part of admissibility; a Lean definition of an admissible tuple
(rather than of the family C) is fine because the corollary quantifies over all elements of C
and needs only each element to be admissible.
Open: whether "linear growth" might be intended as uniform over C. I take per-function.

## The constructor (unit Trial.Admissible.mk)
If Admissible is a structure, its constructor .mk just packages the fields above; it is to be
judged on the same reading: it should take exactly the fields listed and nothing more.

Comparison (verdict recorded 2026-11-12T17:57:23Z):
# Comparison: MVFBSDE.Trial.Admissible

Lean (from `review show`): for `c : Trial n m d N` (fields `y₀ : Vec n → Vec m`,
`z : Fin N → Vec n → Mat m d`), `c.Admissible` is the structure with two fields,
`Measurable c.y₀` and `∀ i : Fin N, Measurable (c.z i)`. Nothing else.

Because `show` prints `Measurable` without its σ-algebras, I read the declaration's own source
text after locking (MVFBSDEContinuous/DeepBSDE.lean, lines 51-54) and the abbreviations
`Vec k = EuclideanSpace ℝ (Fin k)`, `Mat k l = EuclideanSpace ℝ (Fin k × Fin l)`
(MVFBSDE/Basic.lean). No σ-algebra is passed explicitly, so `Measurable` uses the instance on
EuclideanSpace, which is the Borel σ-algebra (it is a Borel space). That matches the paper's
"measurable functions from R^n to R^m / R^{m x d}" (line 3057ff), read as Borel.
(Reading those lines I also saw, on the same screen, the neighbouring declarations
`trialFamily` and `LinearGrowth`; I did not need them for this verdict.)

Matches:
- y₀ : R^n -> R^m measurable; z_i : R^n -> R^{m x d}, i = 0..N-1 (Fin N), each measurable.
- No extra condition (no continuity, Lipschitz, boundedness, adaptedness): nothing added.
- Matrix norm: Mat as EuclideanSpace over Fin m × Fin d carries the Frobenius norm, the paper's
  trace inner-product norm (line 785ff).

Differs from my locked reading:
- My reading expected the corollary's "functions in C are of linear growth" might be part of
  admissibility. It is not: `Admissible` is measurability only, and its docstring says so. The
  paper's own definition of a trial element (line 3057ff: "parametric families of measurable
  functions") is measurability only; linear growth is an additional hypothesis printed in
  Corollary 4.3. So as a rendering of "a trial element", the definition is exactly the
  paper's. It does NOT by itself carry Corollary 4.3's linear-growth hypothesis; the statement
  unit of Corollary 4.3 must add that hypothesis separately (per function, existential
  constant), and must be checked for it there. If the author meant `Admissible` to be the
  corollary's whole hypothesis on C, it would be broader than printed (missing linear growth).
- "Parametric family" and the product structure of C are not part of this definition (they are
  properties of the family, not of an element): harmless, as the corollary quantifies over each
  element of C.

Representation choices (harmless): R^n as `EuclideanSpace ℝ (Fin n)`; R^{m x d} as
`EuclideanSpace ℝ (Fin m × Fin d)` rather than `Matrix`; the index set N_{<N} as `Fin N`;
"measurable" as Borel measurability via the instance; the tuple as a structure `Trial`.

Verdict: faithful with representation choices.

Witness: —
Verdict: faithful with representation choices — Representation choices, each harmless:
1. R^k is `EuclideanSpace ℝ (Fin k)`: the same space, Euclidean norm, Borel σ-algebra.
2. R^{m x d} is `EuclideanSpace ℝ (Fin m × Fin d)`: same vector space; its norm is the
   Frobenius norm, which is the paper's |z| = sqrt(tr(z* z)); the Borel σ-algebra is the same.
3. The index set {0, ..., N-1} is `Fin N`: a bijection, nothing lost.
4. "measurable" is `Measurable` with the default (Borel) instance on both sides; I read the
   source to confirm no other σ-algebra is passed.
5. The tuple (y_0, {z_i}) is the structure `Trial`; admissibility is a separate Prop over it.
Note (not a representation choice): the linear growth required in Corollary 4.3 is not part of
this predicate; it must appear in the corollary's statement.

Coverage (recorded with the verdict): every clause, in one Lean statement
Disagreements with the author's review (shown 2026-11-12T17:57:23Z): None. No author review is recorded for this unit. The author's account (audit/READINGS.md,
row 58) says what I found: `Trial.Admissible` is measurability of y_0 and every z_i only, and
Corollary 4.3's linear growth is asked separately by the statements that need it, with one
constant per function, which is the reading I locked. I have not checked those statements;
the linear-growth hypothesis must be confirmed in the review of the Corollary 4.3 and
Remark 4.3 statement units.
