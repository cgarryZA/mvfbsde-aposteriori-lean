### RSZ:lemma:a_prior_time_error: MVFBSDE.PaperSpec.a_prior_time_error
Pins: manuscript RSZ 2007.07731v3; project 594e7dcfeb16374b52c1e42d9fc5de93e519d5bf; hash ed839d34f480cba13bfc8cf72226ce78 (pl-fp-v1:8f9ed7ee4b5972b4333e0cddd94f8efab3fd74c0716bc8c1019e3d7957cac84e); source source=RSZ:lemma:a_prior_time_error@ed447a8c0fb29c13a2b92ae8ff94e0b95b49983c16ab158761c68be76345d4e8
Reviewer: llm:claude-auditor-ab (model, claude-auditor-ab, self-declared); 2026-11-13T16:25:34Z; same model family as the author: unknown
Phase 1 specification (locked 2026-11-13T16:21:28Z):
# Reading (my interpretation): Lemma A.3 (arXiv v3)

Setting: Section 4 setting: W d-dim Brownian motion, F augmented filtration of W and an
independent F_0, generator (b,sigma,f,g) (possibly random) satisfying (H.1) (constants
G full rank m x n, alpha, beta_1, beta_2 >= 0 with the sign conditions, L) and (H.2) (time
modulus omegabar: increasing, [0,inf] -> [0,inf], vanishing and continuous at 0, uniform in
(x,y,z,mu), a.s.). (X,Y,Z) in M^2 the (unique) solution of the continuous MV-FBSDE
(eq:fbsde_conts_intro). N in N arbitrary (no "N large"), tau_N = T/N, t_i = i tau_N.
Zbar_i = (1/tau_N) E_i[int_{t_i}^{t_{i+1}} Z_s ds] for i < N (its cadlag extension only
matters at grid points). (X^pi,Y^pi,Z^pi,M^pi) in S_N any solution of (eq:MV-fbsde_exp) on
pi_N driven by the Brownian increments (M^pi a grid martingale, M_0 = 0, strongly orthogonal
to W). dX = X - X^pi, dY = Y - Y^pi, dZ_i = Zbar_i - Z^pi_i (at grid points).

Conclusion: for all eps_1, eps_2 > 0,
  alpha E|G dX_N|^2 + sum_{i<N} E[ beta_2 |G dX_i|^2 + beta_1 (|G^* dY_i|^2 + |G^* dZ_i|^2) ] tau_N
  <= sum_{i<N} E[ eps_1 (|dY_i|^2 + |dZ_i|^2) + eps_2 |dX_i|^2 ] tau_N
     + C ( omegabar(tau_N)^2 + R_pi(X,Y,Z) )
     + C tau_N^{1/2} ( sum_{i<N} E[|dX_i|^2 + |dY_i|^2 + |dZ_i|^2] tau_N + E|M^pi_N|^2 ).
(The "%\\ %&\quad" in the source only removes a line break; the C(omegabar^2 + R_pi) term is
printed.) R_pi(X,Y,Z) = max_{i<N} sup_{t in [t_i,t_{i+1}]} (E|X_t - X_i|^2 + E|Y_t - Y_i|^2)
  + sum_i E int_{t_i}^{t_{i+1}} |Z_t - Zbar_i|^2 dt.

Quantifiers: for all eps_1, eps_2 > 0 there is C, depending ONLY on eps_1, eps_2 and the
constants of (H.1) -- T, alpha, beta_1, beta_2, L, G (Remark 3.? on constant dependence:
spectral norms of G and its pseudo-inverses, not the dimensions) -- such that for every N,
every such setting with those constants (any xi_0, any generator, any omegabar) and every
solution, the inequality holds. So C must come before N, before the solution, before
omegabar and the generator; it is the same C in both C-terms. The weakest acceptable form:
forall eps1 eps2 >0, exists C, forall N and data. A Lean form with C chosen after N or after
the generator/solution would be weaker (mismatch on quantifier order). Allowing C to depend on
T and on G is fine; allowing dependence on omegabar, xi_0, N or the dimensions of
specific data is not.
Ambiguities: whether "constants in (H.1)" includes T and the dimensions (T yes, it is fixed in
(H.1); Remark says no explicit dimension dependence). Norms: |.| Euclidean/Frobenius.

Comparison (verdict recorded 2026-11-13T16:24:52Z):
Lean (a_prior_time_error, "as printed"): for all n,m>0, T>0, G, alpha, beta_1, beta_2, L and
eps_1, eps_2>0 there is C>0 such that for every d>0, every Brownian setting (Section 4
filtration), xi_0, generator with (H.1) for exactly these constants, every modulus rho with
(H.2), every N>=1, every solution (X,Y,Z) of (1.1) (X,Y in M^2, Z and sigma(Theta) Ito
integrands, b, f a.s. integrable, both equations a.s. for each t) and every solution u in S_N
of (2.1) driven by the Brownian grid values: AprioriTimeErrorBound holds.

Match with my reading: hypotheses (H.1)-(H.2), the continuous solution, Zbar, the discrete
solution in S_N, delta's at grid points, for all N (no "N large"), for all eps>0. Quantifier
order: C after eps and the (H.1) constants (T, G, alpha, beta_1, beta_2, L) and before the
data, omegabar, N and the solutions -- exactly "C depending only on eps_1, eps_2 and the
constants in (H.1)". C is also uniform in d (only n, m enter, through the type of G), which
is stronger than the weakest reading and consistent with the paper's remark that its
constants do not depend explicitly on the dimensions. The bound itself is reviewed in the
definition unit and matches. "The solution" of (1.1) read as any solution (unique anyway).
No adaptedness hypothesis: literal (H.1).
Verdict: faithful with representation choices, coverage full.

Witness: —
Verdict: faithful with representation choices — Representation choices:
1. C uniform in d (and in N, the generator, xi_0, omegabar): "depending only on eps_1, eps_2
   and the constants in (H.1)"; independence of d is stronger than the weakest reading
   (should d count as a constant of (H.1)) and matches the paper's remark on dimensions.
2. N >= 1 for N in the paper's naturals; "the solution" of (1.1) as any solution.
3. omegabar as a monotone map [0,inf] -> [0,inf] (ENNReal), inequality in [0,inf]: all terms
   are nonnegative, so it is equivalent to the real inequality.
4. Zbar's cadlag extension is not modelled: only its grid values enter the lemma.
5. M^pi a grid martingale (discrete time), as S_N is a space of processes on pi_N.

Coverage (recorded with the verdict): every clause, in one Lean statement
Disagreements with the author's review (shown 2026-11-13T16:25:04Z): No author review is recorded for this unit. Against audit/READINGS.md: none. The constant's
placement (after eps and the (H.1) constants, before d and the data) matches the printed
"depending only on eps_1, eps_2 and the constants in (H.1)", in the same way as row 40 reads
Lemma A.2.
