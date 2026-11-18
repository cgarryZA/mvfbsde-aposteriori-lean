Lean: rule57Λ l j = (round (2 * √2 ^ (l * (j - 1)))).toNat. Paper (5.7): Λ = [2 √2^{l(j-1)}],
j = 2..9, l = 3,4,5. Argument order (l, j) is Lean's; the exponent is the product l(j-1) as printed;
factor 2 inside the rounding. No ties (integer or irrational argument). Checked against Table 1:
(j,l) = (8,4) 32768, (8,5) 370728, (9,4) 131072, (9,5) 2097152 all agree with the formula. It is
the number of regression samples per time step (Fin Λ in sampleLaw and IsOutput57), not the 10^4
evaluation paths. Extended to all l, j : ℕ.
