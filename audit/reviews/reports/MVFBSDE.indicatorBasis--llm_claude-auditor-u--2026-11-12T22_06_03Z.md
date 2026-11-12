### RSZ:eq:TrueError, RSZ:eq:errorEstimate, RSZ:sec5.1:basis: MVFBSDE.indicatorBasis
Pins: manuscript RSZ 2007.07731v3; project 1ab44cf27952e465062ed9c516e41279b1998fe1; hash 6e8e0a3c9ff26e647b1cdb6eeb7bf11f (pl-fp-v1:b9e832a3ff3b95e9e6348948e61f48b044f133f11483ca4a0f9035be442ac004); source source=RSZ:sec5.1:basis@44e0a84593df2b80db9fb459a8475913eeb5d4a6ef60467b3517ad8f84f72520
Reviewer: llm:claude-auditor-u (model, claude-auditor-u, self-declared); 2026-11-12T22:06:03Z; same model family as the author: unknown
Phase 1 specification (locked 2026-11-12T22:01:26Z):
# Reading (my interpretation): indicatorBasis

l.3386-3393: for K >= 3 and a computational domain [x_min, x_max] (x_min < x_max implicit),
gamma = (gamma_1..gamma_K) : R -> R^K with
gamma_1 = 1_{(-inf, x_min)}, gamma_K = 1_{[x_max, inf)},
gamma_{k+1} = 1_{[x_min + (x_max-x_min)(k-1)/(K-2), x_min + (x_max-x_min)k/(K-2))}, k = 1..K-2.
So K-2 equal half-open cells cover [x_min, x_max); with the two tails, the indicators partition
R (exactly one equals 1 at each x) when x_min < x_max. Index conventions to check: 1-based in the
paper (gamma_1..gamma_K); a 0-based Lean index must shift consistently (cell k+1 for k=1..K-2
means the interior basis functions are gamma_2..gamma_{K-1}, the cell of gamma_{k+1} has left
end x_min + (x_max-x_min)(k-1)/(K-2)). Open/closed ends: tails (-inf,x_min) open at x_min,
[x_max,inf) closed at x_max, cells closed left open right. K < 3 is not defined by the paper. In
5.1 the domain is [0,2] (l.3535).

Comparison (verdict recorded 2026-11-12T22:04:20Z):
Lean (0-indexed, j : Fin K): j = 0 -> 1_{(-∞, x_min)} (Iio); else j = K-1 -> 1_{[x_max, ∞)}
(Ici); else 1 on Ico(x_min + (x_max - x_min)(j-1)/(K-2), x_min + (x_max - x_min) j/(K-2)).
Paper (1-indexed): γ_1 = Iio x_min, γ_K = Ici x_max, γ_{k+1} on [x_min + Δ(k-1)/(K-2),
x_min + Δ k/(K-2)) for k = 1..K-2. Lean index j = paper index j+1; the interior cell of Lean index
j = k is the paper's γ_{k+1}: same endpoints; open/closed ends as printed; the (j - 1) is real
subtraction (j >= 1 in that branch), K - 2 real and positive for K >= 3. Matches for K >= 3.
Representation choices: 0-indexing; for K < 3 the Lean gives values (K = 1: only Iio; K = 2:
Iio, Ici) where the paper defines nothing; x_min < x_max not required.

Witness: —
Verdict: faithful with representation choices — 1. 0-based indexing (Lean index j = paper's γ_{j+1}): harmless, endpoints checked to coincide.
2. K < 3 and x_min >= x_max are given junk-but-defined values; the paper defines the basis only
   for K >= 3 on a domain [x_min, x_max] (here [0, 2]); harmless as long as uses take K >= 3,
   which nkK guarantees.

Coverage (recorded with the verdict): every clause, in one Lean statement
Disagreements with the author's review (shown 2026-11-12T22:04:33Z): none
