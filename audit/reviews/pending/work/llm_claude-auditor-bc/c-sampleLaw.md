Lean: sampleLaw T N Λ Pc = product over Fin Pc × Fin N × Fin Λ of gaussianReal 0 (T/N): i.i.d.
centred Gaussians with variance T/N = τ_N, indexed by Picard iteration p, time step i, sample λ.
Paper: for each i, (ΔW_i^λ)_{λ=1}^Λ independent copies of ΔW_i ~ N(0, τ_N), introduced inside the
p-th Picard iteration.
Matches: the variance τ_N (not 1, not T), centred, independence across λ, and across i (my reading:
needed for the simulated paths (5.4) to be Euler paths of a Brownian motion; the paper implies it).
Choice: one independent family for each Picard iteration (fresh samples per p). The paper's text
admits that reading and the reuse reading (one family for all p; the notation carries no p);
this law fixes the fresh one. IsOutput57 takes the samples as an arbitrary function of p, so the
reuse reading is expressible there; only this law excludes it.
Independence from the evaluation Brownian motion: the law lives on its own space, so the weights
are fixed when the error is evaluated, as "a given numerical solution" says. N = 0 gives variance
0 over an empty index set: irrelevant. (T/N).toNNReal: T/N > 0 for T > 0.
