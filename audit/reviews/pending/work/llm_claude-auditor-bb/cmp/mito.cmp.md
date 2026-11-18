Lean: `IsMatItoIntegralAt P F T W H t J` iff there are real J^{aj} with each J^{aj} an
IsItoIntegralAt of the entry H^{aj} (extended by zero off [0,T]) against W^j, and J = (sum_j
J^{aj})_a a.s.
Paper: int_0^t Z dW in R^m for Z in R^{m x d} (and sigma in R^{n x d}), coordinate a being
sum_j int Z^{aj} dW^j. Index convention matches (rows = output coordinates, columns = Brownian
coordinates); a.s. identification as in the paper. Extension by zero off [0,T] is invisible for
t in [0,T]. Inherits the representation choices of IsItoIntegralAt (characterisation by property;
degenerate when an entry has no adapted simple approximants), harmless in SolvesMVFBSDEOn which
requires IsItoIntegrand of the integrand. Verdict: faithful with representation choices, coverage
full.
