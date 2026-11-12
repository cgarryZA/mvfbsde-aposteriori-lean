### RSZ:rmk:constant_dependence: MVFBSDE.PaperSpec.deep_bsde_constant_dependence
Pins: manuscript RSZ 2007.07731v3; project 8dd6ca02e0a93131287cb17b8a4cb856f80ecc01; hash ed839d34f480cba14da6d0df3113edeb (pl-fp-v1:32557b89becc436fd3f0a7dc50d752f35eda0b537703b556bd9a02570e94b1c4); source source=RSZ:rmk:constant_dependence@d4bbd811636031dd7efd9f9d76212596e7402abbc1a577310ab5b1366e258da4
Reviewer: llm:claude-auditor-r (model, claude-auditor-r, self-declared); 2026-11-12T21:04:52Z; same model family as the author: unknown
Phase 1 specification (locked 2026-11-12T21:01:42Z):
# Reading: spec:MVFBSDE.PaperSpec.deep_bsde_constant_dependence (my interpretation)

Unit: Remark 3.1's last sentence, applied to Corollary 4.3 (Deep BSDE terminal loss).

## The result whose constant is meant (Corollary 4.3, tex ~3085)
Under (H.1)-(H.2), and the functions in the trial class C-script = Y x prod_{i<N} Z_i are of
linear growth (Y: measurable R^n -> R^m; Z_i: measurable R^n -> R^{m x d}); (X,Y,Z) the solution
of (1.1). There is C > 0 such that for all sufficiently large N and all (y_0, {z_i}) in
C-script:
  err(Xh^{y,z}, Yh^{y,z}, Zh^{y,z})
  <= C ( omega-bar(tau_N)^2 + R_pi(X,Y,Z) + E|Yh^{y,z}_N - g(Xh^{y,z}_N, law(Xh^{y,z}_N))|^2 ),
where (Xh,Yh,Zh)^{y,z} is the explicit Euler scheme (4.6): Xh_0 = xi_0, Yh_0 = y_0(Xh_0),
Zh_i = z_i(Xh_i), forward Euler for X with b, sigma at the joint law, and for Y with -f tau_N
+ Zh_i Delta W_i, Delta W_i Brownian increments. err as in (4.1).
- Since C-script depends on N, "functions of linear growth" is read per N (no uniform growth
  constant is stated). Linear growth only serves to put the scheme's output in S^0_N.
- C is chosen before N and before the trial functions: it does not depend on C-script, on the
  growth constants, or on (y_0, z).

## What this unit asserts
The C can be K(T, alpha, beta_1, beta_2, L, |G|_2, |G^+|_2), one K for all m, n, d, omega-bar,
xi_0, generators, trial classes (and their growth constants), N and trial functions. See the
common part below.

## Common part: what Remark 3.1's last sentence asserts (my interpretation)

Passage: Remark 3.1 (arXiv v3, tex line 2137). Its first sentences say the constant C of
Theorem 3.2 depends on T, alpha, beta_1, beta_2, L of (H.1), the spectral norm of G in (H.1)(1),
the spectral norm of (G^*G)^{-1}G^* if m >= n, and that of (GG^*)^{-1}G if n >= m; "in
particular" C does not depend explicitly on m, n, d. The last sentence says "similar remarks"
apply to the constant C of Proposition 4.1, Theorem 4.2 and Corollary 4.3. This unit is one of
those three.

### Reading of "depends on" (mine)
- Because of "in particular ... does not depend explicitly on m, n, d", I read the list as
  exhaustive: C can be taken as a value K(T, alpha, beta_1, beta_2, L, |G|_2, |P|_2) of one
  function K into (0, infinity), where P is the pseudo-inverse factor of the case. K does not
  take m, n, d as arguments, so one K serves every dimension triple.
- Remark: when m >= n, (G^*G)^{-1}G^* is the Moore-Penrose pseudo-inverse G^+ (n x m); when
  n >= m, (GG^*)^{-1}G (m x n) is the adjoint of G^+ = G^*(GG^*)^{-1}, so it has the same
  spectral norm as G^+. When m = n both equal G^{-1}. So "|P|_2 = |G^+|_2" in every case is
  a harmless way to state it. Using a different matrix norm (Frobenius, entrywise max) would not
  be the paper's: those differ from the spectral norm by dimension-dependent factors, which is
  exactly what the remark says C avoids.
- C is NOT allowed (by this reading) to depend on: the modulus omega-bar of (H.2); the initial
  datum xi_0; the integrability data b(.,.,0,delta_0), sigma(...), f(...), g(.,0,delta_0)
  of (H.1)(3); the probability space, filtration or Brownian motion; the solution (X,Y,Z);
  N; the approximation; the dimensions m, n, d (except implicitly through the norms). The
  proofs of Lemma A (appendix, tex ~5427) and Proposition 4.1 say C "depends only on the
  constants in (H.1)" and is independent of N, and omega-bar enters only through the printed
  term omega-bar(tau_N)^2; this supports the reading.
- "the constants in (H.1)": alpha, beta_1, beta_2, G (with its side conditions alpha+beta_1>0,
  beta_1+beta_2>0, beta_1>0 if m<n, alpha>0 and beta_2>0 if m>n, G full rank) and L, and T.
  The K may legitimately depend on all of these values; it may be any function (the remark
  gives no form, no monotonicity, no continuity).
- The remark speaks only of C. The threshold for "all sufficiently large N" (an N_0) is not
  mentioned. Weakest reasonable reading: N_0 may depend on all the data (including omega-bar,
  xi_0, the generator itself). A Lean statement that also makes N_0 uniform states more than the
  paper (broader); one that lets N_0 depend on the data matches. A Lean that lets C (not N_0)
  depend on the data does not express the remark.

### Quantifier order expected
  exists K : (T, alpha, beta_1, beta_2, L, s_G, s_P) -> (0,inf), such that
  for all m, n, d, T>0, every setting of Section 4 (d-dim Brownian motion W, filtration generated
  by W and an independent F_0), every generator (b,sigma,f,g) and xi_0 satisfying (H.1) with
  the constants alpha, beta_1, beta_2, G, L, and (H.2) with some modulus omega-bar,
  [with (X,Y,Z) the solution of (1.1)]
  exists N_0, for all N >= N_0 [and the result's further universally quantified objects],
  the result's inequality(ies) hold with C := K(T, alpha, beta_1, beta_2, L, |G|_2, |G^+|_2).
Variant acceptable to me: K quantified after T (or after any of its own arguments) but before
m, n, d and the rest. Not acceptable: K (or C) chosen after m, n, d, after omega-bar, after the
generator or after xi_0.

### (H.2), as it must enter
There is a function omega-bar: [0, inf] -> [0, inf], increasing (I read "increasing" as
non-decreasing, monotone; the paper does not say strictly), omega-bar(0) = 0 and continuous at
0, such that for P-a.e. omega (one null set, my reading of "for P-a.s. omega, all t, s, ...")
and all t, s in [0,T], all (x,y,z), all mu in P_2(R^{n+m+md}), and phi in {b, sigma, f} (not g),
|phi(omega,t,x,y,z,mu) - phi(omega,s,x,y,z,mu)| <= omega-bar(|t-s|). omega-bar is deterministic
and chosen before omega. Its codomain includes infinity, so omega-bar(tau_N) may be +infinity
for some N; then the bound is trivial in the extended reals. A real-valued Lean modulus is a
restriction (narrower) only if the bound is meaningful there; since for sufficiently large N,
tau_N small and omega-bar continuous at 0 makes omega-bar(tau_N) finite, a real-valued modulus
for small arguments would be harmless, but a Lean requiring omega-bar finite everywhere is an
added hypothesis: I will judge it as such unless I can see it recovers the printed one.

### Standing assumptions of Section 4
W is a d-dimensional Brownian motion; the filtration is the augmented filtration of W and an
independent F_0; the generator satisfies (H.1) (all three items: monotonicity with G,
Lipschitz with L, integrability with xi_0 in L^2(F_0)); the grid pi_N is uniform with
tau_N = T/N (Section 1/2 convention); the solution (X,Y,Z) in M^2 is unique (stated, from an
extension of Bensoussan et al.); the discrete solution (X^pi,...) of (2.1) exists for large N
(Theorem 2.? / proof says "N sufficiently large such that (2.1) admits a unique solution").
Coefficients may be random (omega-dependent), measurable.

### Ambiguities
1. Whether "depends on" is exhaustive: I take yes (the "in particular" sentence).
2. "Similar remarks" for Section 4: I take it as the same parameter list; the remark does not
   add omega-bar to the list, and the proofs agree.
3. "does not depend explicitly on m, n, d": uniform over all dimension triples, i.e. K has no
   dimension argument; implicit dependence through |G|_2, |G^+|_2 is allowed.
4. N_0's dependence: not addressed by the paper.
5. Remark 3.1 is a remark with a proof sketch ("can be seen by examining the proofs"); it is a
   claim the paper makes, which I do not attempt to check.

Comparison (verdict recorded 2026-11-12T21:04:10Z):
# Comparison: spec:MVFBSDE.PaperSpec.deep_bsde_constant_dependence

The unit's single declaration states Corollary 4.3 "as printed" with the remark's dependence of
C built into the quantifier order.

Result-specific check: the trial classes are given for each N as Y_N (set of maps R^n -> R^m)
and Z_N i (sets of maps R^n -> R^{m x d}), C-script_N = Y_N x prod_i Z_N i (trialFamily). The
hypotheses: every element of every C-script_N is measurable (Admissible: printed, "families of
measurable functions") and each of its functions has linear growth (LinearGrowth with its own
constant K: printed "of linear growth", no uniform constant). These are quantified after C, so
C does not depend on the trial classes or growth constants: matches. For N >= N_0 and every c in
C-script_N, errCont(deepX, deepY, deepZ) <= C(rho(tau_N)^2 + R_pi + terminalLoss), with the
scheme (4.6) as deepState (Xh_0 = xi_0, Yh_0 = y_0(xi_0), Zh_i = z_i(Xh_i), explicit Euler steps
with the joint law of (Xh_i, Yh_i, Zh_i), Brownian grid increments) and terminalLoss =
E|Yh_N - g(Xh_N, law Xh_N)|^2. Matches.
Further representation choice: "parametric family" is rendered as an arbitrary set of
functions. "Parametric" puts no mathematical restriction (any set is parametrised by itself),
and the Lean claim for arbitrary sets includes the parametric ones.

Verdict: faithful with representation choices.

## Common to the three constant-dependence units

Quantifier order in the Lean: for all T > 0, for all real alpha, beta_1, beta_2, L, kappa,
kappa_1, kappa_2, there is C > 0 such that for all n, m, d >= 1, every G in R^{m x n} with
specNorm G = kappa, (n <= m -> specNorm((G^T G)^{-1} G^T) = kappa_1), (m <= n ->
specNorm((G G^T)^{-1} G) = kappa_2), every probability space, Brownian setting S (d-dim BM,
initial sigma-algebra independent of it), xi_0 and generator with AssumptionH1 for exactly
(G, alpha, beta_1, beta_2, L), every modulus rho with TimeRegularity, every solution (X,Y,Z) of
(1.1), there is N_0 such that for all N >= max(1, N_0) [and the result's further objects] the
inequality(ies) hold with C.

Checked against my locked reading:
- C is chosen after (T, alpha, beta_1, beta_2, L, |G|_2, the two pseudo-inverse norms) and
  before m, n, d, the probability space, xi_0, the generator, rho (the (H.2) modulus), the
  solution, N and the approximation. By choice this is the same as "C = K(listed parameters)"
  for one function K with no dimension argument: matches, including that C does not depend on
  omega-bar, xi_0 or the integrability data.
- The norm: `specNorm` is the operator norm of `Matrix.toEuclideanLin A` between Euclidean
  spaces, i.e. the spectral norm. Not Frobenius. Matches.
- The pseudo-inverse factors are written exactly as printed: (G^T G)^{-1} G^T when m >= n,
  (G G^T)^{-1} G when n >= m (G real, so G^* = G^T). Matrix inverse is total in Lean, but
  AssumptionH1 -> MonotonicityConstants gives G.rank = min m n, so the inverted Gram matrix is
  invertible in each case where the hypothesis is used. In the irrelevant case the kappa is an
  unconstrained parameter; since C must then work for every value of it, this asks no more than
  the paper (take C = max of the two case functions when m = n). Matches.
- N_0 is chosen after all data: the weakest reading of "all sufficiently large N", which the
  remark does not constrain. Matches.
- (H.2) as `TimeRegularity`: rho : [0,inf] -> [0,inf] (ENNReal), Monotone, rho 0 = 0, continuous
  at 0, one P-null set outside which for all t, s in [0,T], all theta, all mu in P_2, the bound
  holds for b, sigma, f (not g). rho is quantified after the generator and before the solution;
  C before rho. Matches my reading (including the codomain [0, inf], so no finiteness added).
- (H.1) constraints on the constants (full rank, signs, the m vs n positivity cases) are inside
  AssumptionH1 (MonotonicityConstants); the remark's parameters alpha, beta_1, beta_2, L are the
  ones (H.1) is asserted with. Matches.
- Section 4 setting: BrownianSetting with the filtration = null-set augmentation of the right-
  continuous version of F_0 v sigma(W_s, s <= t). The paper says "augmented filtration generated
  by W and an independent F_0"; the right-continuous regularisation is the standard augmented
  Brownian filtration. I read the source of `GridAdaptedL2` (MVFBSDE/Setting.lean): MemL2At at
  F_{t_i}, the paper's grid sigma-algebras. These definitions belong to their own units; I did
  not re-review them here.
- Non-vacuity: the witness (kernel-checked, standard axioms only) exhibits a probability space,
  Brownian setting, generator with AssumptionH1 at (G = 1, alpha = 0, beta_1 = 1, beta_2 = 0,
  L = 1), (H.2) with rho = 0, a continuous solution with E|Y_t|^2 = t (non-trivial), and a
  discrete solution / S^0_N element for every N >= 1. So the hypotheses are jointly satisfiable
  with non-trivial data.

Representation choices (all harmless): Omega in `Type` (universe 0); the parameters as values
kappa, kappa_1, kappa_2 rather than a function K (equivalent by choice); quantities in [0, inf]
(ENNReal) with C entering as ofReal C, which loses nothing since every side is non-negative and
may be infinite as in the paper's extended-real reading; "the solution" of (1.1)/(2.1) rendered
as "every solution" (existence and uniqueness are separate results; for the paper's unique
solution this is the same claim); N >= 1 explicit (tau_N = T/N needs it).

Witness: —
Verdict: faithful with representation choices — Representation choices, each harmless:
1. C is chosen after real parameters (T, alpha, beta_1, beta_2, L, kappa, kappa_1, kappa_2) and
   before n, m, d and all data, instead of being written as a function K of them: equivalent by
   choice; no dimension argument, as the remark requires.
2. In the case where a pseudo-inverse norm is irrelevant (m < n for kappa_1, m > n for kappa_2)
   its kappa is an unconstrained parameter; C must work for every value, which is no stronger
   than the paper's claim (C = max of the two case constants works).
3. Omega ranges over `Type` (universe 0) only.
4. Errors, R_pi, the estimator, the loss and omega-bar take values in [0, inf] and C enters as
   ofReal C > 0: all printed quantities are non-negative and the paper's modulus is [0, inf]
   valued.
5. "the solution" of (1.1) (and of (2.1) in Proposition 4.1) is quantified as "every solution";
   existence and uniqueness are separate results, so for the paper's solution this is the same.
6. N >= 1 is explicit, needed for tau_N = T/N.
7. "parametric family" rendered as an arbitrary set of measurable functions: "parametric" puts no mathematical restriction on a family, and the claim for all sets includes the parametric ones.

Coverage (recorded with the verdict): every clause, in one Lean statement
Disagreements with the author's review (shown 2026-11-12T21:04:17Z): Disagreements with the author's account (READINGS.md row 64 and the recorded scope note): none.
The author's reading of "similar remarks" (the same parameter list, nothing from (H.2), C before
xi_0, the solution and the trial families, N_0 after the solution) is the reading I locked
independently, and the Lean's quantifier order carries it.
