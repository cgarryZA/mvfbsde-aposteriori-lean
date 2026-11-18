Comparison of `PaperSpec.StabilityFromAdapted P F T gen G beta1 beta2 N0 C` with the estimate of
Proposition 2.1 (used by Prop 2.1 and by Prop 2.4's "N_0 the natural number in Proposition 2.1").

What it says: for every N >= 1 with N >= N0, every grid driving martingale W (grid-adapted, L^2, grid martingale,
E_i[Delta W_i Delta W_i^*] = tau_N I_d), every lam in [0, 1], every u in the grid space S_N (InSN: grid-adapted L^2
X, Y, Z, M; M_0 = 0 a.s.; M a grid martingale; M W^* a grid martingale) solving (2.3) with gen, admissible
sources s and xi0 in L^2(F_0), and every u' in S_N solving (2.3) with the same lam, G, beta's, ANOTHER
generator gen' (measurable, (H.1)(3) integrability, ADAPTED), sources s', xi0' in L^2(F_0; R^n):
  errorSq(u, u') <= C * ( E|xi0 - xi0'|^2 + E|lam(g - g')(X'_N, Law X'_N) + eta - eta'|^2
     + sum_{i<N} [ E|lam(f - f')(t_i, Th'_i, Law Th'_i) + gamma_i - gamma'_i|^2 tau
                 + E|lam(b - b')(t_i, Th'_i, Law Th'_i) + phi_i - phi'_i|^2 tau
                 + E|lam(sigma - sigma')(...) + psi_i - psi'_i|^2 tau ] ),
with errorSq = max_{i<=N}(E|X_i - X'_i|^2 + E|Y_i - Y'_i|^2) + sum_{i<N} E|Z_i - Z'_i|^2 tau + E|M_N - M'_N|^2.

Matches the printed estimate: LHS exactly; all RHS terms, evaluated along the SECOND (bar) solution with its
law, generator difference first-minus-second, sources first-minus-second, tau_N factors, sum over i < N;
same lam and same G, beta_1, beta_2 in both systems; xi0' in R^n (the printed R^m is a typo); N0 then
"for all N >= N0" with C fixed before N, lam, solutions, sources, second generator.

Differences:
1. DRIFT TERM: Lean states lam (b - b') + phi - phi' (lam outside the source difference), reading (a) of my
   reading. arXiv v3 prints the parenthesis opened and never closed; the journal (Prop 2.4 there) closes it
   after phi_i - phib_i, i.e. lam (b - b' + phi - phi'). The Lean is the reading parallel to the f, sigma, g terms
   and to the appendix's (A.1); it is NOT the journal's literal text, and the literal arXiv text is
   unbalanced. This is a resolution of a typesetting defect, which should be named where the claim is
   stated.
2. The second generator is required measurable and ADAPTED in addition to (H.1)(3); the paper prints only
   (H.1)(3). Under the owner's standing convention (coefficients adapted) this is the paper's claim; read
   literally it restricts the second generator (narrower). Measurability is implicit in "generator".
3. Quantified over ALL grid driving martingales W (the paper fixes W in the setting) and over the grid space
   S_N (which contains the printed space): both make the property stronger than the per-W, printed-space
   estimate; instantiating W and restricting to printed-S_N solutions recovers it.
4. N >= 1 added (N in N starts at 1 in the paper); C a real with ENNReal.ofReal C (C <= 0 would make the
   property demand errorSq = 0; positivity is left to the users, as C > 0 in the paper).
5. lintegral-valued expectations: infinite RHS makes the inequality trivial, as in the paper.

Verdict: broader (stronger) in the quantification over W and solutions in the grid space, with the standing
adaptedness convention for the second generator and the drift-term reading (a). The printed Prop 2.1
estimate for a fixed W, solutions in printed S_N and an adapted second generator is the instance. Because the
property is stronger, using it as a HYPOTHESIS (Prop 2.4's "N_0 of Prop 2.1") makes that statement require
more than the paper's hypothesis - to be checked in Prop 2.4's own review.
