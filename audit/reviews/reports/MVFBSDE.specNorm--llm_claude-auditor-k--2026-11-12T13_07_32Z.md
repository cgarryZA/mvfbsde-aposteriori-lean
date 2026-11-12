### RSZ:rmk:constant_dependence: MVFBSDE.specNorm
Pins: manuscript RSZ 2007.07731v3; project 53cdd418e75d0279c694d2694f1f8eda2f2e7454; hash 7d416d86d52e853358c0794834ef87f6 (pl-fp-v1:18ee3fb30528e5819c93fea0cff962ddcf41c38c14e42856739d10e400fe538a); source —
Reviewer: llm:claude-auditor-k (model, claude-auditor-k, self-declared); 2026-11-12T13:07:32Z; same model family as the author: unknown
Phase 1 specification (locked 2026-11-12T13:05:45Z):
# Reading (mine): the spectral norm, as used in Remark 3.1 (and in the proof of Lemma A.2 / Prop. 2.1)

The paper never defines "spectral norm" beyond naming it; the only defining sentence is in the
appendix (line 4707: the symbol ||G|| "denotes the spectral norm of G"). Lemma A.2's statement
also uses ||G||^2 (line 4274). Remark 3.1 (line 2137) names the spectral norms of three real
matrices: G in R^{m x n}; (G^*G)^{-1}G^* in R^{n x m} (when m >= n); (GG^*)^{-1}G in R^{m x n}
(when n >= m). Here ^* is transposition (notation paragraph, line ~795).

Object (my interpretation, the standard meaning): for a real matrix A in R^{p x q} with p,q >= 1,
||A|| = sup { |Ax| : x in R^q, |x| <= 1 } = sup_{x != 0} |Ax|/|x|, where |.| is the Euclidean
norm on R^q and on R^p (the paper's |.|, induced by the usual inner product). Equivalently the
largest singular value of A, = sqrt(largest eigenvalue of A^*A).

Parameters: the two dimensions p, q (arbitrary, rectangular matrices are needed: G is m x n with
m != n allowed). Domain: real matrices. Value in [0, infinity).

Conventions / edge cases: ||0|| = 0. Not the Frobenius norm (the paper's |.| on matrices,
|z| = sqrt(tr(z^*z)), is Frobenius; the spectral norm is a different, smaller-or-equal quantity,
and the paper distinguishes them by notation ||.|| vs |.|). Not the max-entry norm or the l1/linf
operator norms. Properties a faithful definition must have: |Ax| <= ||A|| |x| for all x, and
||A|| is the least such constant; ||A^*|| = ||A||.

What the text leaves open: nothing material; a Lean definition via the L2 operator norm on
Euclidean spaces, via sqrt of the maximal eigenvalue of A^*A, or via the max singular value would
all be the same object. A definition returning the Frobenius norm, or a norm with respect to the
sup norm on R^q (Mathlib's default norm on functions Fin q -> R), would not be faithful.
Remark 3.1 itself is a prose remark on what C depends on; this unit is only the norm.

Comparison (verdict recorded 2026-11-12T13:07:12Z):
# Comparison: MVFBSDE.specNorm vs "the spectral norm" (Remark 3.1; also line 4707)

Lean: for A : Matrix (Fin k) (Fin l) R, specNorm A = || toContinuousLinearMap (toEuclideanLin A) ||,
the operator norm of x |-> A x as a map EuclideanSpace R (Fin l) -> EuclideanSpace R (Fin k).

Matches my reading line by line: real rectangular matrices of any shape (needed for G in
R^{m x n}, (G^*G)^{-1}G^* in R^{n x m}, (GG^*)^{-1}G in R^{m x n}); Euclidean (L2) norms on both
domain and codomain (toEuclideanLin, not the sup norm Mathlib puts on Fin l -> R); operator norm
= sup |Ax| over |x| <= 1 = largest singular value. Not the Frobenius norm. Value in [0, oo),
||0|| = 0.

Only edge: k = 0 or l = 0 gives 0; the paper's dimensions are >= 1, so this is outside the
paper's domain and does not affect any use. No hypothesis, no totalisation issue (a finite-
dimensional linear map is always continuous).

The unit is the norm only; Remark 3.1's prose claim about what C depends on is not stated here,
hence coverage partial (the definition is one ingredient of the remark).

Verdict: faithful.

Witness: —
Verdict: faithful
Coverage (recorded with the verdict): part of the claim, in one Lean statement
Disagreements with the author's review (shown 2026-11-12T13:07:19Z): none. The author's account (READINGS row 33: operator norm between Euclidean spaces) is mine.
