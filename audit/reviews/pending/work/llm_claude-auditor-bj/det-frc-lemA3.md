Representation choices, each harmless:
1. Probability space not required complete: adding null sets changes no object of the lemma.
2. "The solution" of (1.1) rendered by `SolvesMVFBSDE` (any solution; X, Y in the dt reading of
   M^2, Z progressive): under (H.1)-(H.2) such solutions have L^2 values at every time, and
   quantifying over every solution is at least as strong as over the unique one.
3. The cadlag extension of Zbar enters only through grid values Zbar_i, computed by `zBar` with
   an L^2 integrand, so the conditional expectation is the paper's.
4. Values in [0, oo] (lintegrals, rho(tau)^2 possibly oo): the paper's quantities are the same
   extended reals; no sSup or totalisation issue (lattice sup in [0, oo]).
5. C may depend on n, m: implied by its dependence on G, whose shape is m x n.
6. C uniform in d: the paper's own list of "the constants in (H.1)"; against a reading where C
   may depend on d this makes the Lean broader, never narrower.
7. Adaptedness of the coefficients (`IsAdapted`): the owner's standing convention; (H.1) as
   printed does not state it.
