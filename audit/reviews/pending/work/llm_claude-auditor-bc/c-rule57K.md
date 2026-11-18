Lean: rule57K j = (max ⌈√2 ^ (j - 1)⌉ 3).toNat. Paper (5.7): K = max{⌈√2^{j-1}⌉, 3}, j = 2..9, the
number of basis functions (γ_1..γ_K, the basis being defined for K >= 3).
Matches exactly: ceiling of the real √2^{j-1} (Int.ceil, exact, not floating point), max with 3.
Values on j = 2..9: 3,3,3,4,6,8,12,16. In IsOutput57 it is used as the number of basis functions
(Fin K, indicatorBasis with K-2 interior cells), which is the paper's K. Extended to all j : ℕ.
