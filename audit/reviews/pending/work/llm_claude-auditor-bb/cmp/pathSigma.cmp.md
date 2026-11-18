Lean: `S.pathSigma t = sup_k sup_{s in [0, min t T]} sigma(W^k_s)`.
Paper: the natural sigma-algebra of W up to t, sigma(W_s : s <= t), for t in [0,T].
Matches exactly on [0,T]: all d coordinates, s <= t inclusive, s >= 0. For t > T it is frozen at
T and for t < 0 it is trivial; the paper uses only [0,T]. No null sets (they come in
`filtration`). Verdict: faithful, coverage full.
