Extra hypothesis excluded by the paper: `SolvesMVFBSDEOn` requires Z and σ(·,Θ_·,P_{Θ_·}) to be
progressively measurable (`IsItoIntegrand.progressive`); the paper's M² asks only for F-adapted,
square-integrable processes. Solutions whose Z (or σ(Θ)) is adapted and jointly measurable but
not progressive are excluded. Fix: state the clause for `PaperSolution` (as the `_paper` clause
does), or add a bridge lemma that every `PaperSolution` has a modification satisfying
`SolvesMVFBSDEOn` with the same grid values, Z̄_i and R_π.
