1. The Ito integral is given by its defining property (L^2 limit of elementary integrals along
   every adapted simple approximating sequence) rather than as a function; for an F-Brownian
   motion and an integrand of the paper's class this determines J up to a.s. equality and is
   satisfied by the Ito integral.
2. Value outside the domain: for an integrand with no adapted simple approximants the predicate
   holds for every measurable J. Harmless where the predicate is used in SolvesMVFBSDEOn, which
   requires `IsItoIntegrand` (progressive, jointly measurable, E int |h|^2 finite) for the
   setting's filtration; a use without that hypothesis would make the integral arbitrary.
3. Approximants with bounded coefficients on partitions starting at 0: the standard dense class.
4. The matrix integral is the vector of row sums of the entrywise integrals, the existential over
   the entrywise integrals being harmless since each is unique a.s. in the paper's class.
