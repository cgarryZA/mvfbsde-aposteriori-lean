### RSZ:thm:wp_bwd_imp: MVFBSDE.PaperSpec.wp_bwd_imp
Pins: manuscript RSZ 2007.07731v3; project 682856cba0a24af0ee88469a140b5dfa5ee7b9d7; hash ed839d34f480cba13be2798704776eaa (pl-fp-v1:1b8f377bf302b965151d2d7b0045492fa04ca8f65ddb50804bcb4e0dda862b3c); source source=RSZ:thm:wp_bwd_imp@6443ecd8db93f921f2c45dad9fe53208325938e2610bed4ba459d238f8ea9fd2
Reviewer: llm:claude-auditor-j (model, claude-auditor-j, self-declared); 2026-11-12T12:34:08Z; same model family as the author: unknown
Phase 1 specification (locked 2026-11-12T12:27:53Z):
# Reading of spec:MVFBSDE.PaperSpec.wp_bwd_imp (my interpretation)

Expected clause: Theorem 2.5 as printed (no adaptedness).

## Theorem 2.5 of arXiv v3 (line 1482): my reading

Hypothesis: (H.1) (generator measurable, monotone, Lipschitz, integrable at (0, delta_0),
xi_0 in L^2(F_0)), W as in the setting. Conclusion: there is N_0 such that for every N >= N_0,
system (2.1) on pi_N (forward Euler with b, sigma, backward with f, Z Delta W + Delta M,
X_0 = xi_0, Y_N = g(X_N, law of X_N)) has exactly one solution (X, Y, Z, M) in S_N.

- "For all sufficiently large N" = exists N_0, for all N >= N_0. N_0 may depend on all the
  data (the theorem says nothing on its dependence); it must not depend on N.
- W and the covariance condition: E_i[Delta W_i Delta W_i^*] = tau_N I_d involves N. The
  statement makes sense either with one W satisfying it on every uniform grid, or with a W per
  N. In the second reading, whether N_0 may depend on the whole family is not said; a version
  with N_0 uniform over the family is the stronger. Any formalisation must say which; either
  is a reasonable reading, but one where the covariance condition is required only at a
  single fixed N while N varies would be wrong.
- Solution: a 4-tuple in S_N (M strongly orthogonal martingale, M_0 = 0). Uniqueness among
  4-tuples in S_N, not only triples. Law arguments P_{(X_i,Y_i,Z_i)} and P_{X_N} are the laws
  under P of the solution's own components (McKean-Vlasov).
- Adaptedness: as for Prop. 2.4, (H.1) prints no adaptedness of the coefficients except at
  (0, delta_0). "As printed" = without it; "adapted" = plus exactly the F_t- (resp. F_T-)
  measurability of omega -> coefficient for fixed other arguments.
- Vacuity: (H.1) is satisfiable (e.g. the linear generator b = -beta1 G^* y, sigma =
  -beta1 G^* z, f = beta2 G x, g = G x with suitable G); the Lean hypotheses must remain
  satisfiable.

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
# Comparison for spec:MVFBSDE.PaperSpec.wp_bwd_imp (verdict: broader)

## Theorem 2.5: what the Lean says

∀ n, m, d > 0, T > 0, probability space, filtration, ξ_0, generator, constants with (H.1) ⇒
∃ N_0 ≥ 1, ∀ N ≥ N_0, ∀ W driving martingale on π_N, (∃ u, u ∈ S_N ∧ u solves (2.1)) ∧
(any two solutions in S_N agree a.s. at every grid index).

Matches: "for all sufficiently large N" as ∃ N_0 ∀ N ≥ N_0; a solution is a 4-tuple in S_N
satisfying (2.1) (`IsSolution = InSN ∧ SolvesScheme`; `SolvesScheme` is (2.1) term by term,
including the McKean-Vlasov laws of the solution's own components, X_0 = ξ_0 a.s. and
Y_N = g(X_N, P_{X_N})); uniqueness among 4-tuples.

Differences:
- The covariance condition depends on N, and the Lean takes W per N (after N), with N_0 before
  W: uniform over all driving martingales on π_N. My reading allowed either one W valid on all
  grids or a family W^N; the Lean implies both readings (instantiate W := W^N or W restricted to
  π_N). It is stronger than the printed claim, which says nothing on N_0's dependence on W.
- The generalisations of the shared section (weaker measurability, no completeness or
  right-continuity, W only a grid martingale).
- No adaptedness assumed: this is the printed sentence.

Vacuity: (H.1) satisfiable; the conclusion is a genuine existence and uniqueness claim.
Instantiation: the printed claim for a given setting follows by applying the Lean to the same
data with W (or W^N) restricted to π_N.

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
Verdict: broader — Broader. Instantiation: apply the Lean to the paper's data with W (or W^N) restricted to π_N;
the paper's measurability, completeness and right-continuity imply the Lean's weaker hypotheses.
Strengthening: N_0 uniform over the driving martingale on π_N. Representation choices: grid
processes and grid martingales (Definition 2.1, "defined on π_N").

Coverage (recorded with the verdict): every clause, in one Lean statement
Disagreements with the author's review (shown 2026-11-12T12:33:25Z): No author review is recorded for this unit (`review author` shows none). I read audit/READINGS.md after the verdict. Disagreements: READINGS.md does not record that N_0 is chosen before W (uniform over driving martingales on pi_N), a strengthening of the printed 'for all sufficiently large N'. Row 13 says Theorem 2.5 is false without adaptedness; if so, this as-printed clause is a false printed statement and should be refuted beside the adapted one; I did not check that claim.
