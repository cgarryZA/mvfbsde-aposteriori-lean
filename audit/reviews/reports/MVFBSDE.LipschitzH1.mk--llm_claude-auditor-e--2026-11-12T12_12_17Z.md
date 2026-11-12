### RSZ:assum:fbsde_discrete_exp, RSZ:item:lipschitz_exp: MVFBSDE.LipschitzH1.mk
Pins: manuscript RSZ 2007.07731v3; project 0e7b15c8643cb54f8926872c12acf0091a3aaf49; hash 36afc59917fb59490000000000000000 (pl-fp-v1:9c02545308a374c9a82701b8d65b96bc4386fce6b5bdba67b72ca0a904a099c2); source —
Reviewer: llm:claude-auditor-e (model, claude-auditor-e, self-declared); 2026-11-12T12:12:17Z; same model family as the author: unknown
Phase 1 specification (locked 2026-11-12T12:08:10Z):
Unit LipschitzH1.mk: the constructor of the Lipschitz predicate, read with it.

# Reading: Lipschitz condition (H.1)(2) (my interpretation)

There exists a constant L >= 0 such that for P-a.e. omega (one null set, chosen before t and the
arguments: "for P-a.s. omega in Omega, all t in [0,T], ..."), for all t in [0,T], all
theta_1, theta_2 in R^n x R^m x R^{m x d}, mu_1, mu_2 in P_2(R^{n+m+md}), and nu_1, nu_2 in
P_2(R^n):
  |phi(omega,t,theta1,mu1) - phi(omega,t,theta2,mu2)| <= L (|theta1-theta2| + W_2(mu1,mu2))
       for phi = b, sigma, f;
  |g(omega,x1,nu1) - g(omega,x2,nu2)| <= L (|x1-x2| + W_2(nu1,nu2)).
One L for all four coefficients. Norms Euclidean (Frobenius on matrices), W_2 for the Euclidean
metric on R^{n+m+md} (resp. R^n).
Quantifier order: L exists first, independent of omega and t; the exceptional null set is
uniform over t, theta, mu, nu. A weaker reading (for each t, theta, mu, a.s.) is not what is
printed; it is weaker. A Lean version that requires the inequality for every omega (no null
set) is stronger than printed (a narrower assumption), though for a random generator one could
modify on a null set; flag either way.
L >= 0 (a constant, real).

Comparison (verdict recorded 2026-11-12T12:11:34Z):
Unit LipschitzH1.mk: the constructor, taking 0 ≤ L and the a.e. bounds; judged with the predicate.

# Comparison: LipschitzH1 (fields nonneg, ae)

Lean: 0 ≤ L, and ∀ᵐ ω ∂P, (∀ t ∈ [0,T], IsLipschitzW2 L (b ω t) ∧ IsLipschitzW2 L (σ ω t) ∧
IsLipschitzW2 L (f ω t)) ∧ IsLipschitzW2 L (g ω).
Paper (H.1)(2): there exists L ≥ 0 such that for P-a.s. ω, all t ∈ [0,T], all θ_i, μ_i ∈ P_2,
ν_i ∈ P_2, the Lipschitz bounds for b, σ, f, g with the same L.
Matches: one L for the four coefficients, L ≥ 0, a single exceptional null set chosen before
t, θ, μ, ν (the ∀ᵐ encloses the ∀ t), t over [0,T], laws in P_2, Euclidean norms and W₂.
L is a parameter (the existential is taken by the user of the predicate), harmless.
Verdict: faithful.

Witness: —
Verdict: faithful
Coverage (recorded with the verdict): every clause, in one Lean statement
Disagreements with the author's review (shown 2026-11-12T12:11:46Z): none. READINGS.md row 17: one null set for all arguments, as I read it.
