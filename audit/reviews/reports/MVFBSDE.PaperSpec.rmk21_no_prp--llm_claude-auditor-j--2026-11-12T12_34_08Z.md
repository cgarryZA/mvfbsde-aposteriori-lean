### RSZ:sec2:rmk21-no-prp: MVFBSDE.PaperSpec.rmk21_no_prp
Pins: manuscript RSZ 2007.07731v3; project 682856cba0a24af0ee88469a140b5dfa5ee7b9d7; hash ed839d34f480cba1d7ba18d1060a1e2b (pl-fp-v1:857fce474b8defa343c60cead8a2e5919cc9c7ac13f25daa5c26df513d0cbf11); source source=RSZ:sec2:rmk21-no-prp@40b6e0732cb1400e07eceae88b0333966e9850ea091a0f5e3f1b1d0bba1c5660
Reviewer: llm:claude-auditor-j (model, claude-auditor-j, self-declared); 2026-11-12T12:34:08Z; same model family as the author: unknown
Phase 1 specification (locked 2026-11-12T12:27:53Z):
# Reading of spec:MVFBSDE.PaperSpec.rmk21_no_prp (my interpretation)

Expected clause: the first claim of Remark 2.1 (failure of PRP in general).

## Remark 2.1, first claim (lines 888-896): my reading

Claim: martingales with jumps, in particular the paper's discrete-time martingale (W_i), do not
in general have the predictable representation property (PRP), explained ("i.e.") as: for a
given martingale U in M^2(0,T; R^m) there may be no process Z with Delta U_i = Z_i Delta W_i
and Z_i square integrable and F_{t_i}-measurable for all i < N.

- Logical content (my reading): an existence claim: there is a setting admissible for the paper
  (probability space, filtration, N, W an F-martingale in M^2 with E_i[Delta W_i Delta W_i^*] =
  tau_N I_d) and an F-martingale U in M^2 with values in R^m such that no adapted
  square-integrable Z satisfies Delta U_i = Z_i Delta W_i for all i < N. "In general" makes it
  a "not always" claim, not "never". The general sentence about martingales with jumps is a
  citation of a well-known fact; the "in particular" part is the paper's own setting.
- Typo: Z_i in L^2(F_{t_i}; R^m) cannot multiply Delta W_i in R^d to give R^m unless d = 1; the
  intended range is R^{m x d}. A clause with Z in R^{m x d} (or d = 1) is the printed claim
  read sensibly; I would accept either and say so.
- Whether the counterexample's W should satisfy the paper's standing conditions: "in
  particular the discrete-time martingale (W_i)" points to W of (2.1), so yes; a witness
  without the covariance condition covers "martingales in general" only.
- Witnesses are easy (my observation): increments taking three values, or a filtration larger
  than that of W with U independent of W. The claim is weak; any honest witness proves it.
- Not claimed: anything about M or the KW decomposition (next sentences).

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


Comparison (verdict recorded 2026-11-12T12:33:19Z):
# Comparison for spec:MVFBSDE.PaperSpec.rmk21_no_prp (verdict: faithful with representation choices)

## Remark 2.1, failure of the PRP: what the Lean says

∃ m, d > 0, T > 0, N ≥ 1, a probability space, a filtration 𝓕 and a driving martingale W on π_N
(grid-adapted, L^2, grid martingale, conditional covariance τ_N I_d), and an R^m-valued
grid-adapted L^2 grid martingale U, such that there is NO grid-adapted L^2 family Z_i in
R^{m×d} with ΔU_i = Z_i ΔW_i a.s. for all i < N.

Is it a claim the remark prints? Yes: the sentence "in general do not enjoy the predictable
representation property, i.e., for a given martingale U ... there may not exist Z ..." is an
existence-of-a-counterexample claim, and the clause states exactly the "i.e." explanation for the
paper's discrete-time W. The opening generality ("martingale processes with jumps") is a cited
well-known fact that the clause does not cover; I treat the "i.e." sentence as the remark's
claim.

Representation choices (harmless):
- Z_i in R^{m×d} where the paper prints L^2(F_{t_i}; R^m): the printed range is a typo unless
  d = 1 (Z_i ΔW_i must be in R^m); the clause even lets d be chosen, so d = 1 is allowed.
- Grid processes; U ∈ M^2 as a grid-adapted square-integrable grid martingale.
- The witness filtration need not be complete or right-continuous: for an existential this is a
  weakening, but a Lean witness gives a paper witness by completing and extending the filtration
  piecewise constantly between grid times (a.s. statements and grid martingales are unchanged).
- W is required to satisfy the paper's standing conditions, so the witness is the paper's W, as
  "in particular the discrete-time martingale" asks.

Vacuity: an existential; nothing is vacuous. It is weak by nature (as printed).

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
Verdict: faithful with representation choices — Representation choices: (1) Z_i in R^{m×d} for the printed R^m, a typo unless d = 1 (the clause
allows d = 1); (2) grid processes and grid martingales; (3) the witness filtration and space need
not be complete or right-continuous; completion and piecewise-constant extension turn a Lean
witness into a paper witness. Not covered: the general statement about martingales with jumps,
a cited background fact.

Coverage (recorded with the verdict): every clause, in one Lean statement
Disagreements with the author's review (shown 2026-11-12T12:33:26Z): No author review is recorded for this unit (`review author` shows none). I read audit/READINGS.md after the verdict. Disagreements: READINGS.md has no row for Remark 2.1; the Z-range typo (R^m printed, R^{m x d} used) is a deviation from the printed text that should be listed there.
