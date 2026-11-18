Lean: LqRateBound ... X Y N K xmin xmax a b C := lqTrueErr ≤ lqRefErr + ofReal(C/N²) ∧
lqRefErr ≤ lqTrueErr + ofReal(C/N²), in ENNReal.
Paper: (5.5) "LHS = RHS + O(N^{-2})", i.e. |LHS - RHS| ≤ C N^{-2}.
Matches: the two-sided bound is |LHS - RHS| ≤ C/N² when both sides are finite (ENNReal has no
subtraction, so the absolute value is written as two inequalities). The exponent is N^{-2} with N
the number of time steps. It is a predicate at one N with a given C: the O-symbol's quantifiers
(∃ C, for every N / every j along (5.7), and what C may depend on: model constants only, or also
the numerical solution) are left to the claim that uses it — my reading flags exactly these as
the points the claim must fix, together with the range of j (a range of 2..9 only would make the
bound trivial).
Edge cases: both sides = ∞ satisfies the bound; for the solution of (5.1) and bounded ŷ both are
finite, so this does not arise in the claim's setting. C < 0 gives ofReal 0 (a stronger
statement, harmless). N = 0: C/0 = 0, outside the rules' range (N >= 2).
Remark on the printed claim (for the claim's review, not this definition): |a+b|² - |b|² =
|a|² + 2ab, with a = X_{t_i} - X^MS_i of size O(N^{-1}) in L²; the cross term is of order
N^{-1}‖X^MS - X̂^P‖, so an O(N^{-2}) bound with C uniform over numerical solutions is doubtful.
