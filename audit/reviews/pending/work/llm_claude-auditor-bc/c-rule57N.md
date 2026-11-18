Lean: rule57N j = (round (2 * √2 ^ (j - 1))).toNat, j : ℕ, natural subtraction, ℕ power.
Paper (5.7): N = [2 √2^{j-1}], [x] the nearest integer, j = 2..9.
Matches: factor 2 outside the power and inside the rounding, base √2, exponent j-1, nearest-integer
rounding. Mathlib's round rounds half up; 2√2^{j-1} is an integer (j odd) or irrational (j even),
never a half-integer, so no tie arises and every nearest-integer convention gives the same value.
On j = 2..9 the values are 3,4,6,8,11,16,23,32 (positive, so toNat is the identity), agreeing
with Table 1 (N = 23, 32). The definition extends to all j : ℕ (j = 0 and j = 1 both give 2 by
natural subtraction); the paper's range is a matter for the claims that use it.
