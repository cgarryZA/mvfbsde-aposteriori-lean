Lean: `SolvesMVFBSDEOn S xi0 gen X Y Z` (constructor fields): X, Y in M^2 for S.filtration
(F_t-strongly measurable for each t in [0,T], jointly measurable, E int_0^T |U|^2 < infinity);
Z an IsItoIntegrand for S.filtration (jointly measurable, progressively measurable on [0,T], E
int_0^T |Z|^2 < infinity); s -> sigma(omega, s, Theta_s, Law(Theta_s)) an IsItoIntegrand; a.s.
s -> b(...) and s -> f(...) integrable on [0,T]; for every t in [0,T] there is an Ito integral J
of sigma(...) at t (IsMatItoIntegralAt, against the setting's W, for S.filtration) with X_t =
xi0 + int_{[0,t]} b(...) ds + J a.s.; for every t in [0,T] there are Ito integrals J_T, J_t of Z
at T and t with Y_t = g(X_T, Law(X_T)) + int_{[t,T]} f(...) ds - (J_T - J_t) a.s. Laws are
Measure.map of the triple Theta_s = (X_s, Y_s, Z_s) and of X_T.
Paper: (1.1) for all t in [0,T], each equality a.s.; (X, Y, Z) in M^2 for the augmented filtration
of Section 4; the ds-integrals pathwise Lebesgue, the dW-integrals Ito integrals; joint law of
the triple in the coefficients b, sigma, f and the law of X_T in g.
Matches: the solution space (M^2 for the augmented filtration, square integrability as E int |.|^2,
my reading), pointwise-in-time almost-sure equations (not a.s. simultaneously in t), the
backward integral int_t^T Z dW = int_0^T - int_0^t, the joint law of the triple and the marginal
law of X_T, Omega-dependent coefficients, xi0 as given (its L^2(F_0) property belongs to H.1(3),
assumed by the theorems). Degenerate integrals ruled out: integrability of b, f along the
solution is required, so a non-integrable drift cannot be totalised to 0; the Ito integrals are
taken for integrands proved to be in the class, so IsMatItoIntegralAt is not degenerate.
Differs (all choices of version or conditions for the printed expressions to be defined):
(1) Z progressively measurable (paper: adapted, with measurability implicit): every adapted
measurable process has a progressive modification, and replacing Z by it changes Z only dt x dP
a.e. and each Z_s only a.s., so laws Law(Theta_s), the integrals and all quantities in Prop 4.1,
Thm 4.2, Cor 4.3 (E|X_t - .|^2, E int |Z - .|^2, E_i int Z ds) are unchanged. (2) sigma(.,Theta,
Law(Theta)) required progressive and in H^2: the paper's int sigma dW presupposes it is an Ito
integrand; square integrability follows from Lipschitz + H.1(3); progressivity needs the
coefficients adapted (a standing assumption per the project) and a progressive version of
(X, Y), which exists (X, Y have continuous versions from the equations). (3) a.s. integrability
of b, f along the solution: needed for the printed ds-integrals; follows from Lipschitz +
H.1(3). (4) joint measurability of X, Y: needed for E int |.|^2. (5) The generator is defined on
all measures; at the dt-null set of times where Law(Theta_s) is not in P_2 the Lean evaluates it
anyway; this affects only integrands on a null time set.
Strict reading: items (1)-(2) exclude some versions of a paper solution, but every paper solution
has a version that is a Lean solution with the same X, Y at every t a.s., and the claims using
the notion are invariant under that change. Verdict: faithful with representation choices,
coverage full.
