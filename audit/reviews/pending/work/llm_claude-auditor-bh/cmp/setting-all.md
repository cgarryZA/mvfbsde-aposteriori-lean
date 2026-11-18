### Setting: Brownian motion defined for all times (narrower than the paper)
`MVFBSDE.BrownianSetting P d` requires a d-dimensional Brownian motion (LevyStochCalc
MultidimBrownianMotion) on the given space, defined for all times t >= 0, and an initial
sigma-algebra F_0 independent of the sigma-algebra of the whole path (all times). The filtration is
the augmentation of the right-continuous regularisation of F_0 v sigma(W_s : s <= t): on [0,T] this
is the paper's augmented filtration. The paper (l.2373-2379) only has W on [0,T] and F_0 independent
of W on [0,T]. On a space carrying only a Brownian motion on [0,T] (for instance Wiener space on
C[0,T] with trivial F_0) no extension beyond T with increments independent of F_T exists, so such
instances of the paper's statement are not instances of this one. The printed claim can be
recovered from this one by passing to a product extension of the space (all quantities only use
times in [0,T] and transfer), but that argument is not part of the statement. So the unit is
narrower than the printed claim, by the requirement that W extend to all times on the same space
with F_0 independent of the whole path.
