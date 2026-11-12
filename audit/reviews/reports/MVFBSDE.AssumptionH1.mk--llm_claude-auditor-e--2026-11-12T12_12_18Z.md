### RSZ:assum:fbsde_discrete_exp: MVFBSDE.AssumptionH1.mk
Pins: manuscript RSZ 2007.07731v3; project 0e7b15c8643cb54f8926872c12acf0091a3aaf49; hash 73da8566a7c72b6c0000000000000000 (pl-fp-v1:30af6d40f178254448877132daff8c738beddcd5efb833b7e8c6055cf4a80472); source —
Reviewer: llm:claude-auditor-e (model, claude-auditor-e, self-declared); 2026-11-12T12:12:18Z; same model family as the author: unknown
Phase 1 specification (locked 2026-11-12T12:08:11Z):
Unit AssumptionH1.mk: the constructor of the assumption structure, read with it.

# Reading: Assumption (H.1) as a whole (my interpretation)

Setting: n, m, d >= 1, T > 0, complete probability space with complete right-continuous
filtration F = (F_t)_{t in [0,T]}; a generator (b, sigma, f, g) with the domains of the preamble;
an initial condition xi_0 (named in (H.1)(3)).
(H.1) is the conjunction:
 (0) b, sigma, f, g measurable (jointly; see measurability reading);
 (1) there exist G full rank m x n, alpha, beta_1, beta_2 >= 0 with alpha+beta_1 > 0,
     beta_1+beta_2 > 0, beta_1 > 0 if m < n, alpha > 0 and beta_2 > 0 if m > n, such that the
     monotonicity inequalities (M1) for all t in [0,T], Theta_1, Theta_2 in L^2(F), and (M2) hold;
 (2) there exists L >= 0 with the Lipschitz bounds for a.e. omega, all t, theta, mu, nu;
 (3) xi_0 in L^2(F_0;R^n); b, sigma, f at (0,delta_0) in M^2(0,T); g(.,0,delta_0) in L^2(F_T).
Nothing else is printed: no adaptedness of the generator at general arguments, no condition on
W (W's properties are in the text before (2.1)). The constants G, alpha, beta_1, beta_2, L are
existential in the text, but later passages refer to "G, beta_1, beta_2 given in (H.1)", so a
Lean bundling them as data (a structure carrying the witnesses) is a harmless representation
of the existential. Strengthenings to flag: inequality for every omega instead of a.s.; time
restricted to grid times (weaker); added adaptedness/progressive measurability (narrower);
different norm (changes L).

Comparison (verdict recorded 2026-11-12T12:11:35Z):
Unit AssumptionH1.mk: the constructor, taking the four parts; judged with the assumption.

# Comparison: AssumptionH1 (fields measurable, monotone, lipschitz, integrable)

Lean: AssumptionH1 P 𝓕 T ξ₀ gen G α β₁ β₂ L :≡ IsMeasurable T gen ∧ MonotonicityH1 P T gen G α β₁ β₂
∧ LipschitzH1 P T gen L ∧ IntegrabilityH1 P 𝓕 T ξ₀ gen.
Paper (H.1): measurability; (1) with ∃ G, α, β's; (2) with ∃ L; (3).
Matches: the four parts, each compared in its own unit; the constants are parameters (the
existentials of (1), (2) are taken by whoever assumes the predicate, which fits the paper's
later "G, β₁, β₂ given in (H.1)"); no adaptedness of the generator is included (IsAdapted is not
a field), as printed; nothing about W.
Differs: (a) the measurability part is IsMeasurable, the section-wise weakening of the printed
joint measurability (see that unit): the Lean assumption is weaker, so broader. (b) T > 0, P a
probability measure, the filtration complete and right-continuous, and n, m, d ≥ 1 are not part
of the predicate; these are the paper's standing setting, not of (H.1) itself, and their absence
only lets the predicate be stated in more cases (results must assume them where needed).
(c) Representation choices inherited: Bochner integrals in (1), pointwise-in-t reading of M² in (3).
Verdict: broader. Instantiation: the paper's (H.1), with its witnesses G, α, β₁, β₂, L and
P a probability measure, implies AssumptionH1 with those witnesses.

Witness: —
Verdict: broader — Broader: AssumptionH1 is implied by the printed (H.1). Instantiation: given the paper's setting
(P a probability measure, T > 0) and (H.1) with witnesses G, α, β₁, β₂ (item 1) and L (item 2),
AssumptionH1 P 𝓕 T ξ₀ gen G α β₁ β₂ L holds: joint measurability implies IsMeasurable's sections;
(1), (2) are matched literally (expectations exist under (2)-(3)); (3) gives CoeffIntegrability
at every t under the pointwise reading of M² (see CoeffIntegrability's representation choice),
and ξ₀ ∈ L²(F_0). The converse fails only in the measurability part (no measurability in t or in
the law is required). Representation choices inherited: Bochner integrals for the expectations
of (1); pointwise-in-time reading of M²; δ₀ on R^n for g.

Coverage (recorded with the verdict): every clause, in one Lean statement
Disagreements with the author's review (shown 2026-11-12T12:11:47Z): none in substance. READINGS.md row 19 (constants as parameters) and row 1 (no completeness or right-continuity, IsProbabilityMeasure added by statements) agree with my comparison; the measurability part is the weaker IsMeasurable (row 12), hence my 'broader'.
