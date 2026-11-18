# Reading: the topology on P_2(R^k)

My interpretation of arXiv v3, lines 806-833.

P_2(R^k) "endowed with the 2-Wasserstein distance": the topology is the metric topology of W2,
the topology whose open sets are unions of open balls {nu : W2(mu, nu) < r}, mu in P_2, r > 0.
Generating a topology from the open W2-balls (as a subbasis or basis) gives exactly the metric
topology, provided W2 is a (pseudo)metric on P_2 (symmetric, triangle inequality), which holds on
P_2 with finite values. Edge cases a Lean definition must get right: open (strict) balls, not
closed ones (closed balls as a subbasis can give a strictly finer, even discrete, topology); radii
positive (r <= 0 gives the empty set, harmless); W2 finite on P_2 (if W2 takes values in
[0, infinity] or is a real truncation of such, finite on P_2 so harmless); W2 the paper's
(Euclidean norm, power 2, infimum over couplings). The paper does not otherwise use this topology
except through measurability (Borel sets) and the Lipschitz condition (H.1)(2) in W2.
