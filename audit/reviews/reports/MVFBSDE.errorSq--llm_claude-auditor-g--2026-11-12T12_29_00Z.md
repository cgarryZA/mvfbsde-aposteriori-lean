### RSZ:rmk:constant_dependence, RSZ:sec3:estimator-equivalent-to-error, RSZ:thm:error_efficient_discrete_exp, RSZ:thm:error_reliable_discrete_exp: MVFBSDE.errorSq
Pins: manuscript RSZ 2007.07731v3; project e397a21acb1b446b3b6725451124ad6e59cd8d1f; hash 445102eabcc82613cf3a9411c5025506 (pl-fp-v1:1852dd0391e20b9774adfe1eabd2989f85bb490efecf56c155e63d7e5ef4694e); source —
Reviewer: llm:claude-auditor-g (model, claude-auditor-g, self-declared); 2026-11-12T12:29:00Z; same model family as the author: unknown
Phase 1 specification (locked 2026-11-12T12:24:22Z):
# Reading of the squared L^2 error (left side of Theorems 3.1 and 3.2)

This is my interpretation.

Object: for N, the grid pi_N, and two 4-tuples (Xh, Yh, Zh, Mh) and (X, Y, Z, M) of processes on
pi_N (in the paper: the approximation in S_N and a solution of (2.1) in S_N), the nonnegative
real number

  max_{i in {0..N}} ( E|Xh_i - X_i|^2 + E|Yh_i - Y_i|^2 )
  + sum_{i=0}^{N-1} E|Zh_i - Z_i|^2 * tau_N
  + E|Mh_N - M_N|^2,

with tau_N = T/N, |.| the Euclidean norm on R^n, R^m and the Frobenius norm on R^{m x d}.

Conventions and edge cases:
- The max runs over i = 0..N inclusive (both endpoints), and the max is of the sum of the X and
  Y terms at the same i (not the sum of two separate maxima). The Z sum runs over i = 0..N-1,
  weighted by tau_N. The M term is only at the terminal index N.
- All tuples are in S_N, hence square-integrable: every expectation is finite. A Lean
  definition on arbitrary processes may totalise non-integrable expectations; this matters
  only outside S_N.
- Remark 3.1, the prose "equivalent to the squared L^2-error", and Theorems 3.1 and 3.2 all use
  this same quantity. The phrase "squared L^2-error between (Xh,..) and (X^pi,..)" refers to it.
- Order of the arguments (approximation minus solution) is immaterial (squares).

Comparison (verdict recorded 2026-11-12T12:28:13Z):
Lean: errorSq P T N u v = iSup over i in Fin (N+1) of (meanSq(u.X i - v.X i) + meanSq(u.Y i - v.Y i))
+ sum over i in Fin N of meanSq(u.Z i - v.Z i) * ofReal(T/N) + meanSq(u.M N - v.M N), in [0, infinity];
meanSq = lintegral of the squared extended norm; Vec = Euclidean, Mat = Frobenius (Euclidean on
index pairs). Matches my reading term by term: max over i = 0..N of the sum of the X and Y terms at
the same i; Z sum over 0..N-1 weighted by tau_N; M only at N. Differences: values in [0, infinity]
(finite on S_N); defined for all tuples. Verdict: faithful with representation choices.

Witness: —
Verdict: faithful with representation choices — 1. Values in ENNReal via lintegral: on S_N every term is finite, and outside S_N an infinite value is the honest one (no totalisation to 0).
2. max over {0..N} as iSup over Fin (N+1): equal for a finite nonempty index set.
3. tau_N = T/N cast by ofReal: T > 0 and N >= 1 in every use, so it is the positive real step.

Coverage (recorded with the verdict): every clause, in one Lean statement
Disagreements with the author's review (shown 2026-11-12T12:28:21Z): none
