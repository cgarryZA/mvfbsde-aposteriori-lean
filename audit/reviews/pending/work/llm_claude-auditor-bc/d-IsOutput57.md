1. "∈ argmin" as a relation (any minimiser): the output is any result of the algorithm with any
   selection of minimisers, as the paper prints; nothing is selected.
2. Simultaneous minimisation conditions for all i instead of a backward loop: equivalent, because
   the condition at step i depends only on the already-constrained α at i+1.
3. Pc = 0 admits an unconstrained b; the paper's P >= 1, so this case is outside the paper's use
   (a claim universally quantified over outputs is only made stronger by it; a claim that
   requires Pc >= 1 excludes it).
4. Samples as an explicit argument: their law is set separately (sampleLaw/samples57).
