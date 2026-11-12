### RSZ:prop:moc_bwd_imp: MVFBSDE.PaperSpec.moc_bwd_imp_dependence
Pins: manuscript RSZ 2007.07731v3; project 682856cba0a24af0ee88469a140b5dfa5ee7b9d7; hash ed839d34f480cba1478a269a58022b75 (pl-fp-v1:0a8f985bf5d5a6c279b5fa4437f5c544cef28f5d2a40f83fc6d1f8f1f344cc2c); source source=RSZ:prop:moc_bwd_imp@3d28e5e582b674d9a77167a249a8934c1d52d2bad334f8e1851b1c8840374912
Reviewer: llm:claude-auditor-j (model, claude-auditor-j, self-declared); 2026-11-12T12:34:08Z; same model family as the author: unknown
Phase 1 specification (locked 2026-11-12T12:27:52Z):
# Reading of spec:MVFBSDE.PaperSpec.moc_bwd_imp_dependence (my interpretation)

Expected clause: the dependence claim of Proposition 2.4 (c_0 depends only on T, L, G, alpha, beta1, beta2) in the uniform order, without added adaptedness.

## Proposition 2.4 of arXiv v3 (line 1360): my reading

Hypotheses: (H.1) for (b, sigma, f, g) with xi_0 and W as in the setting; beta1, beta2, G the
constants of (H.1)(1); N_0 "the natural number in Proposition 2.1" (Prop. 2.1 asserts the
existence of some N_0 and C, uniform in N >= N_0 and lambda_0 in [0,1], for which its
stability estimate holds; "the" N_0 refers to such an N_0, which Prop. 2.1 does not make
unique); N >= N_0. lambda_0 in [0,1) such that for EVERY (phi, psi, gamma) in M^2 and eta in
L^2(F_T), (2.3) with lambda = lambda_0 and those sources has exactly one solution in S_N.

Conclusion: there is c_0 in (0,1) (open interval: c_0 < 1 strictly and c_0 > 0) such that for
every lambda~ in [lambda_0, lambda_0 + c_0] intersect [0,1] and EVERY source (phi, psi, gamma,
eta), (2.3) with lambda = lambda~ has exactly one solution in S_N.

Quantifier order as printed: setting, N_0, N, lambda_0 (with its hypothesis) are fixed first;
"there exists c_0" comes after them. The clause "depending only on T, L, G, alpha, beta1,
beta2" is a further claim: c_0 can be chosen as a function of those constants alone, i.e.
before N, lambda_0, the sources, xi_0, W, the probability space, the generator (beyond its
constants), and also d (d is not among the listed constants; n and m are fixed by G's shape).
The sentence before the proposition (line 1353-1358) says the same: c independent of
lambda_0. The proof takes c_0 = 1/sqrt(2C) with C from Prop. 2.1 and the Lipschitz constant.

Two clauses I expect:
- the printed claim in the printed order (c_0 after N, lambda_0): weak, since for fixed N and
  lambda_0 the dependence remark adds nothing;
- the dependence claim in the uniform order: exists c_0 in (0,1), for all N >= N_0, all
  lambda_0 in [0,1) satisfying the hypothesis, conclusion; ideally also uniform over all data
  sharing the constants (T, L, G, alpha, beta1, beta2). A version uniform only in N and lambda_0
  (c_0 chosen after the generator, xi_0, W) states "independent of N and lambda_0" but not
  "depending only on the constants"; I would count that as partial coverage of the
  dependence claim.

Edge cases: lambda_0 + c_0 may exceed 1, hence the intersection with [0,1]; lambda_0 = 1 is
excluded. The hypothesis quantifies over all sources, and so does the conclusion; xi_0 is NOT
varied (fixed by (H.1)(3)). A Lean statement must not let the hypothesis be satisfiable only
vacuously (e.g. by an S_N that is empty or a source space that is empty) and must not add
hypotheses on the generator beyond (H.1) except, in the "adapted" clauses, adaptedness.

Adaptedness: (H.1) prints only joint measurability. Without F_t-measurability of
omega -> b(omega, t, theta, mu) etc. the right-hand sides of (2.3) need not be adapted, so an
F-adapted solution may fail to exist for lambda > 0 (my observation; I have not checked whether
the printed statement is then false or only vacuous). An "adapted" clause should be the printed
claim plus exactly: for each t (or each grid time), theta, mu, omega -> b, sigma, f is
F_t-measurable, and omega -> g(omega, x, nu) is F_T-measurable (my reading of what is needed;
nothing printed fixes it). An "as printed" clause must have no such condition.

## Standing setting (my reading of lines 732-874, 919-1011, 1091-1162 of arXiv v3)

- A complete probability space with a complete, right-continuous filtration F on [0,T], T>0,
  in general larger than the filtration of the driving noise. All (in)equalities are a.s.
- Uniform grid t_i = i T/N, i = 0..N; E_i = conditional expectation given F_{t_i}.
- W is an R^d-valued square-integrable F-adapted martingale on [0,T] (possibly piecewise
  constant) with E_i[ΔW_i ΔW_i^*] = (T/N) I_d for all i < N. NB this condition depends on N, so
  a statement "for all large N" either needs one W satisfying it on every uniform grid
  (Brownian-like) or a W given per N; the paper does not say which. (My observation.)
- S_N: 4-tuples (X,Y,Z,M) of F-adapted, square-integrable processes valued in
  R^n x R^m x R^{m x d} x R^m, constant on each [t_i,t_{i+1}), with M_0 = 0, M a martingale
  strongly orthogonal to W (M W^* is a martingale). Only grid values enter the equations.
- (H.1): b, sigma, f : Omega x [0,T] x R^n x R^m x R^{m x d} x P_2(R^{n+m+md}) -> R^n, R^{n x d},
  R^m and g : Omega x R^n x P_2(R^n) -> R^m are *measurable* (jointly; no adaptedness in
  omega is printed); (1) monotonicity with a full-rank G in R^{m x n}, alpha, beta1, beta2 >= 0,
  alpha+beta1>0, beta1+beta2>0, beta1>0 if m<n, alpha>0 and beta2>0 if m>n, the two
  inequalities in expectation for a.s. omega(sic), all t, all square-integrable F-measurable
  Theta_1, Theta_2; (2) Lipschitz with constant L in (theta, W_2) uniformly in (omega, t);
  (3) xi_0 in L^2(F_0), b, sigma, f at (0, delta_0) in M^2 (i.e. F-adapted, square integrable)
  and g(.,0,delta_0) in L^2(F_T). Only at the point (0, delta_0) does (H.1) require adaptedness.
- (2.3): the family indexed by lambda in [0,1] with sources (phi, psi, gamma) in M^2 and eta in
  L^2(F_T), interpolating between the linear system (beta1 terms, beta2 G X, G X_N) at
  lambda=0 and (2.1) (with sources) at lambda=1. xi_0 is the fixed initial value of (H.1)(3).
- "Admits a unique solution in S_N" = there is a solution in S_N and any two solutions in S_N
  agree (a.s., at every grid time; as processes, since they are piecewise constant).
- M^2(0,T): "F-adapted square integrable process"; only its grid values are used. Whether
  "square integrable" means E|phi_t|^2 < infinity for each t or integrability in (t, omega) is not
  said; for the grid values the first is what the equations need (my reading).


Comparison (verdict recorded 2026-11-12T12:33:18Z):
# Comparison for spec:MVFBSDE.PaperSpec.moc_bwd_imp_dependence (verdict: broader)

## Proposition 2.4, dependence of c_0: what the Lean says

∀ n, m > 0, T > 0, G, α, β_1, β_2, L, ∃ c_0 ∈ (0,1), ∀ d > 0, ∀ probability space, filtration,
ξ_0, generator with (H.1) for these constants ⇒ ∃ N_0 ≥ 1, ∀ N ≥ N_0, ∀ W driving martingale
on π_N, ∀ λ_0 ∈ [0,1) with the well-posedness hypothesis ⇒ ∀ λ ∈ [λ_0, λ_0+c_0] ∩ [0,1], ∀
admissible sources, existence and uniqueness in S_N.

This is the strong uniform order of my reading: c_0 is chosen from (T, L, G, α, β_1, β_2) (and
n, m, which G's shape fixes) before d, the probability space, the filtration, ξ_0, the
generator, N, W and λ_0. It does not let c_0 depend on d, which matches "depending only on" the
listed constants (Remark 3.1 makes the same point about dimensions for other constants). The
rest of the statement is identical to the as-printed clause (diff checked), so the same
representation choices and generalisations apply, and the same note on N_0 (∃ N_0, not
"the N_0 of Proposition 2.1"; recovered with Proposition 2.1 by taking the larger threshold).
N_0 may depend on the generator and ξ_0, which the paper allows.

Vacuity: for tuples of constants violating (H.1)(1) the inner statement is vacuous, as it
should be; for admissible constants it is not.

Instantiation recovering the printed dependence claim: the map (T, L, G, α, β_1, β_2) ↦ c_0
given by the Lean; for each setting, threshold max(N_0 of Lean, N_0 of Proposition 2.1).

## Proposition 2.4: what the Lean says

∀ n, m, d > 0, T > 0, probability space, filtration 𝓕, ξ_0, generator, G, α, β_1, β_2, L with
(H.1) ⇒ ∃ N_0 ≥ 1, ∀ N ≥ max(1, N_0), ∀ W driving martingale on π_N, ∀ λ_0 ∈ [0,1),
[∀ admissible sources, (2.3) at λ_0 has a solution in S_N and any two agree a.s.] ⇒
∃ c_0 ∈ (0,1), ∀ λ ∈ [λ_0, λ_0 + c_0] ∩ [0,1], ∀ admissible sources, the same at λ.

Matches my reading: λ_0 ∈ [0,1) (lam₀ ∈ Ico 0 1); c_0 in the open interval (0,1); the interval
[λ_0, λ_0+c_0] ∩ [0,1]; hypothesis and conclusion both over all sources; ξ_0 fixed, not varied;
uniqueness among 4-tuples in S_N.

Differences:
- N_0 is "∃ N_0" in the Lean, not "the N_0 of Proposition 2.1". Under the reading that the
  paper's N_0 is some N_0 Proposition 2.1 provides, the printed claim follows from the Lean
  together with Proposition 2.1, since the property of Proposition 2.1 is upward closed in N_0
  (take the larger threshold). Under a stronger reading (for every N_0 for which Proposition 2.1
  holds) the Lean would be weaker; I take the existential reading as the paper's, so this is a
  representation choice that relies on Proposition 2.1 being stated elsewhere.
- W is given per N (after N) and N_0 is chosen before W: N_0 is uniform over all driving
  martingales on π_N. The paper fixes W in the setting and says nothing on N_0's dependence on
  it. The Lean is stronger here (it implies the printed claim for any fixed W or family W^N).
- The generalisations listed in the shared section (measurability per (t, law); no completeness
  or right-continuity; W only a grid martingale) make the hypotheses weaker.
- No adaptedness of the coefficients is assumed: this is the printed sentence. (H.1) as printed
  only asks adaptedness at (0, δ_0), and the Lean `AssumptionH1` adds nothing more.

Vacuity: the hypothesis on λ_0 is satisfiable (at λ_0 = 0 by Lemma 2.3 and Corollary 2.2 for
large N); (H.1) is satisfiable (linear generator); driving martingales exist on rich Ω. The
statement is not made true by a degenerate case that I can see. Whether it is true without
adaptedness is not my question here; I note only that a non-adapted coefficient could make
adapted solutions fail to exist at λ > 0, in which case the printed claim would itself be false.

Instantiation recovering the printed claim: given the paper's setting (complete space,
right-continuous filtration, jointly measurable generator, a W valid on π_N), apply the Lean to
the same data with W restricted to the grid; the N_0 of the printed claim is the maximum of the
Lean's N_0 and that of Proposition 2.1; the conclusion for N ≥ N_0 is the printed one.

## Shared definitions, checked against the setting of my reading

I followed every definition `show` gives down to Mathlib, and read the source text of
`MemL2At`, `GridAdaptedL2`, `IsGridMartingale`, `IsDrivingMartingale`, `StronglyOrthogonal`,
`InSN`, `Generator.IsMeasurable`, `Generator.IsAdapted`, `CoeffIntegrability`,
`IntegrabilityH1` and `Sources.Admissible` in `MVFBSDE/` (those declarations only) to see the
sigma-algebras that `show` drops: `MemL2At P m X` is `StronglyMeasurable[m] X` and `MemLp X 2 P`;
`GridAdaptedL2` uses `𝓕 (t_i)` at index i; `IsGridMartingale.adapted` is
`StronglyMeasurable[𝓕 (t_i)]`; `Generator.IsMeasurable` is measurability for `m0 ⊗ Borel`;
`Generator.IsAdapted` is measurability for `𝓕 t ⊗ Borel` (b, σ, f, every t in [0,T]) and
`𝓕 T ⊗ Borel` (g); `CoeffIntegrability` uses `𝓕 t` and `𝓕 T`; `IntegrabilityH1.init` uses `𝓕 0`.

Matches: (H.1)(1) (constants: full rank as `rank = min m n`, the sign conditions; the two
inequalities in expectation, for all t in [0,T] and all square-integrable random triples, laws
as push-forwards); (H.1)(2) (a.s. ω, all t, θ, μ, ν in P_2, Euclidean/Frobenius norms, W_2 as
the coupling infimum, L ≥ 0); (H.1)(3) (ξ_0 in L^2(F_0); coefficients at (0, δ_0) in L^2(F_t)
for each t, g in L^2(F_T)); (2.3) and (2.1) term by term, including signs, (1-λ)β_1(-G^*Y_i),
(1-λ)β_1(-G^*Z_i) as `leftMul Gᵀ`, (1-λ)β_2 G X_i, X_0 = ξ_0, Y_N = (1-λ)GX_N + λg(X_N, P_{X_N}) + η;
t_i = i T/N; the driving martingale's conditional covariance τ_N I_d; S_N: grid-adapted
square-integrable X, Y, Z, M, M_0 = 0 a.s., M a grid martingale, M W^* a grid martingale.
"Unique" is existence plus a.s. equality at every grid index of any two solutions in S_N.

Representation choices (harmless, my judgement):
- Processes are grid families (X, Y, M on {0..N}, Z and the sources on {0..N-1}) instead of
  piecewise-constant processes on [0,T]: only grid values enter (2.1)/(2.3), and Definition 2.1
  says the tuples are "defined on π_N". Dropping Z_N is needed for uniqueness to make sense
  (Z_N does not enter the equations).
- Martingale and strong orthogonality are for the grid σ-algebras. Definition 2.1 is ambiguous
  between this and continuous-time martingales; the discrete-time Kunita-Watanabe decomposition
  the paper cites for existence supports the grid reading.
- Sources in M^2(0,T) are represented by their grid values in L^2(F_{t_i}); every such family
  extends to a piecewise-constant adapted process and conversely (per-time square
  integrability reading).
- The monotonicity's "for P-a.s. ω" before an inequality between expectations is dropped; it is
  meaningless there.

Generalisations (Lean asks less than the paper):
- Measurability of the generator only for each fixed t and law (in (ω, θ)), not jointly in all
  variables; joint measurability implies it.
- The filtration need not be complete or right-continuous, the probability space need not be
  complete; W is only a grid martingale (any continuous-time martingale restricted to the grid
  is one).


Witness: —
Verdict: broader — Broader. Instantiation recovering the printed claim: apply the Lean to the paper's data (its
measurability implies the per-(t, law) measurability; its complete right-continuous filtration
is a filtration; its W restricted to π_N is a driving martingale); take the threshold
max(N_0 of the Lean, N_0 of Proposition 2.1). Representation choices: grid processes (Z on
i < N only), grid martingales for M and strong orthogonality, sources as grid L^2 families,
∃ N_0 in place of "the N_0 of Proposition 2.1" (recovered with Proposition 2.1, whose property is
upward closed). Strengthening: N_0 uniform over the driving martingale.

Coverage (recorded with the verdict): every clause, in one Lean statement
Disagreements with the author's review (shown 2026-11-12T12:33:25Z): No author review is recorded for this unit (`review author` shows none). I read audit/READINGS.md after the verdict. Disagreements: none on the dependence order (c_0 before d, the space, the generator, N, W and lambda_0 matches 'depending only on T, L, G, alpha, beta_1, beta_2'). The two unrecorded choices of the as-printed clause (N_0 free existential; N_0 uniform over W) apply here too.
