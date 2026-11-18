Lean: samples57 T l Pc = infinitePi over j : ℕ of sampleLaw T (rule57N j) (rule57Λ l j) Pc: for each
refinement index j an independent family with N = N(j) time steps, Λ = Λ(l,j) samples, variance
T/N(j), Pc iterations; levels independent of each other; l fixed.
Paper: each (j,l) is a separate run with its own samples from (5.7); nothing is said of a joint law
across j. Matches per level (index ranges Fin N(j), Fin Λ(l,j); variance from the same j's N).
Choices: (a) independence across levels (the paper is silent); (b) j over all of ℕ, not 2..9;
(c) fresh samples per iteration, inherited from sampleLaw. (a) matters only to a claim that depends
on the joint law across levels; a statement made for each j, or almost surely for all j jointly
(countable intersection of per-level full-measure sets) depends on each marginal alone.
