# Inventory digest: sec3 (arXiv v3, lines 1515-2354)

Section 3, "A posteriori estimates for discrete FBSDEs". 39 entries in `sec3.json`: 3 numbered
statements (Theorem 3.1, Theorem 3.2, Remark 3.1; all three found by MachineChecked), 4
definitions, 5 further formal running-text claims, 5 expository/empirical/part-of items, and 22
proof steps (13 for Theorem 3.1, 7 for Theorem 3.2 plus 2 pre-proof formal claims it uses). All
restatements and readings below are mine.

Cross-part keys used without a label in the paper (provisional; map them to the other parts'
keys): `intro:notation` (729-834), `intro:w2-coupling-bound` (827-831),
`sec2:driving-martingale` (865-873).

## 1. Entries

| key | number | kind | scope | one line |
|---|---|---|---|---|
| sec3:overview | | running-text | expository | the section bounds the error of any approximation |
| sec3:approximation | | notation | definition | arbitrary (hatX,hatY,hatZ,hatM) in S_N |
| eq:error_law_exp | | definition | definition | the estimator E_pi: 4 terms, maxima over i<N |
| sec3:estimator-reduces-to-intro | | running-text | formal | E_pi(.,.,.,0) equals the intro estimator |
| sec3:estimator-extends-bender | | running-text | expository | generalises a cited BS-Delta-E criterion |
| sec3:estimator-interpretation | | running-text | expository | meaning of the four terms |
| sec3:estimator-monte-carlo | | running-text | empirical | evaluable by Monte Carlo + particles |
| sec3:efficient-reliable-defs | | definition | definition | informal efficiency / reliability |
| sec3:estimator-equivalent-to-error | | running-text | formal | E_pi/C <= Err <= C E_pi (needs N >= N_0) |
| sec3:efficiency-any-grid | | running-text | formal | Thm 3.1 for any grid if a solution exists |
| thm:error_efficient_discrete_exp | Thm 3.1 | theorem | formal | Err >= E_pi / C, C = C(T,L), all N |
| eq:error_delta_bwd_imp | | proof-step | proof-step | E_pi in difference form, A_i, B_i |
| sec3:eff-terminal-term | | proof-step | proof-step | terminal term <= C(E dY_N^2 + E dX_N^2) |
| eq:efficient_error1_bwd_imp | | proof-step | proof-step | E_pi <= C(max dX + max dY + max(A+B)) |
| sec3:eff-A-split | | proof-step | proof-step | A_i into four squares |
| sec3:eff-A-isometry | | proof-step | proof-step | Cauchy-Schwarz; martingale orthogonality |
| sec3:eff-A-covariance | | proof-step | proof-step | E abs(z dW)^2 = tau E abs(z)^2 |
| sec3:eff-lipschitz-diff | | proof-step | proof-step | E dphi^2 <= C E abs(dTheta)^2 |
| eq:efficient_error2_bwd_imp | | proof-step | proof-step | bound of A_i |
| sec3:eff-B-split | | proof-step | proof-step | B_i into four squares |
| sec3:eff-B-orthogonality | | proof-step | proof-step | no cross term dZ dW vs dM |
| sec3:eff-B-isometry | | proof-step | proof-step | isometries for both sums |
| sec3:eff-B-telescope | | proof-step | proof-step | sum of dM increments -> E dM_N^2 |
| sec3:eff-f-sum | | proof-step | proof-step | f-sum by Cauchy-Schwarz + Lipschitz |
| eq:efficient_error3_bwd_imp | | proof-step | proof-step | bound of B_i |
| sec3:eff-conclusion | | proof-step | proof-step | combine |
| eq:Theta_bar_exp | | definition | definition | auxiliary bar processes, explicit recursion at hat |
| sec3:Theta-bar-in-SN | | running-text | formal | bar lies in S_N |
| eq:error_law_Theta_bar_bwd_imp | | running-text | formal | E_pi = (a)+(b)+max E abs(hat-bar)^2 for X, Y |
| sec3:reliability-fine-grids | | running-text | part-of | reliability for fine grids (Thm 3.2) |
| thm:error_reliable_discrete_exp | Thm 3.2 | theorem | formal | Err <= C E_pi for N >= N_0 |
| rmk:constant_dependence | Rmk 3.1 | remark | formal | C depends on T,alpha,beta,L, norms of G only |
| sec3:rel-setup | | proof-step | proof-step | N >= N_0, a solution |
| sec3:rel-recast | | proof-step | proof-step | X^pi and bar as lambda=1 solutions |
| sec3:rel-stability | | proof-step | proof-step | Prop 2.1 instantiated |
| sec3:rel-lipschitz | | proof-step | proof-step | sources -> sup E abs(bar-hat)^2 |
| sec3:rel-terminal-split | | proof-step | proof-step | 3-way split; index shift via i=0 term |
| sec3:rel-to-estimator | | proof-step | proof-step | each piece is a term of E_pi |
| sec3:rel-triangle | | proof-step | proof-step | triangle inequality to hat - X^pi |

Err := max over i in {0..N} of (E|hatX_i - X_i|^2 + E|hatY_i - Y_i|^2) + sum over i in
{0..N-1} of E|hatZ_i - Z_i|^2 tau_N + E|hatM_N - M_N|^2 (the same expression as Prop 2.1's
left side and the norm in Prop 2.4).

## 2. Modelling notes

Objects and the choices the paper leaves open:

- **Grid and index sets.** tau_N = T/N, t_i = i tau_N, i in {0..N}; maxima in E_pi run over
  i in {0..N-1} (terminal index entering as i+1 = N), maxima in Err over {0..N}, sums over
  {0..N-1}. Choice: N >= 1 (needed for the maxima over {0..N-1} to be nonempty; the paper's N
  ranges over the naturals and tau_N = T/N).
- **Filtration.** The paper has a continuous filtration F_t on [0,T] and piecewise-constant
  processes; all proofs in Section 3 use only F_{t_i}. Choice: model the discrete filtration
  G_i = F_{t_i}. Caution: S_N demands that M and M W^* be martingales on [0,T] w.r.t. F_t. For
  piecewise-constant processes this is stronger than the discrete-time property (E[M_{t_{i+1}} |
  F_t] = M_{t_i} for every t in [t_i, t_{i+1}), not only t = t_i). Since Theorems 3.1/3.2
  quantify over all hat in S_N, the discrete reading gives a larger S_N and stronger theorems;
  the proofs support the discrete reading. Record whichever is chosen.
- **Driving martingale W**: R^d-valued, square integrable, martingale, E_i[dW_i dW_i^*] =
  tau_N I_d a.s. for each i < N. Only the grid increments matter.
- **S_N** (Def. 2.1): (X, Y, Z, M) adapted, square integrable, in R^n x R^m x R^{m x d} x R^m,
  M_0 = 0, M martingale strongly orthogonal to W (M W^* martingale). Z_N and M_i for 0<i<N enter
  only through the sums.
- **Norms**: Euclidean on vectors, Frobenius on matrices (<z1, z2> = tr(z1^* z2)); |theta|^2
  = |x|^2 + |y|^2 + |z|^2 on the product. In Lean: EuclideanSpace and Matrix with the Frobenius
  norm (a local instance in Mathlib), or flatten Z to EuclideanSpace (Fin (m*d)).
- **Laws and W2.** Coefficients take a law in P_2(R^{n+m+md}) (joint law of the triple) or
  P_2(R^n). Mathlib has no Wasserstein distance; one must be defined (inf over couplings), with
  the two facts Section 3 uses: W2(P_X, P_Y)^2 <= E|X - Y|^2 for X, Y on one space, and
  W2(mu, delta_0)^2 = second moment of mu (for square integrability of phi(t, hatTheta, law)).
  A formaliser tempted to replace W2 by an abstract "distance dominated by the L^2 distance"
  changes Assumption (H.1); keep W2.
- **Random coefficients** phi: Omega x [0,T] x R^n x R^m x R^{m x d} x P_2 -> ..., measurable;
  Lipschitz "for a.e. omega, all t, all arguments" (one null set). **Adaptedness is not in
  (H.1)** but is used (see Risks): a formaliser must add, as a separate, flagged hypothesis,
  that omega -> phi(omega, t_i, theta, mu) is F_{t_i}-measurable (or progressive measurability).
- **The estimator** (eq:error_law_exp): four terms; expectations of possibly non-integrable
  functions under (H.1)(2) only. Choice: extended-nonnegative-real expectations (lintegral)
  so that the identity in difference form is meaningful, or carry integrability. Do not use a
  Bochner integral without integrability: it returns 0 for non-integrable integrands.
- **Auxiliary processes** (eq:Theta_bar_exp): explicit forward recursion with coefficients
  evaluated at hat; barZ = hatZ, barM = hatM.
- **lambda-family and Prop 2.1** are Section 2's; Theorem 3.2 needs Prop 2.1 exactly at
  lambda_0 = 1 with a zero barred generator.

## 3. Dependency order (edges "A uses B")

- eq:error_law_exp -> def:MV-fbsde, eq:MV-fbsde_exp (notation)
- sec3:estimator-reduces-to-intro -> eq:error_law_exp, eq:error_estimator_intro
- thm:error_efficient_discrete_exp -> assum:fbsde_discrete_exp (item 2 only), eq:MV-fbsde_exp,
  def:MV-fbsde, eq:error_law_exp, intro:w2-coupling-bound, sec2:driving-martingale
- its steps: eq:error_delta_bwd_imp -> sec3:eff-terminal-term -> eq:efficient_error1_bwd_imp;
  sec3:eff-A-split, sec3:eff-A-isometry, sec3:eff-A-covariance, sec3:eff-lipschitz-diff ->
  eq:efficient_error2_bwd_imp; sec3:eff-B-split, -orthogonality, -isometry, -telescope,
  sec3:eff-f-sum -> eq:efficient_error3_bwd_imp; all three -> sec3:eff-conclusion
- eq:Theta_bar_exp -> sec3:Theta-bar-in-SN; eq:error_law_exp + eq:Theta_bar_exp ->
  eq:error_law_Theta_bar_bwd_imp
- thm:error_reliable_discrete_exp -> thm:stab_exp (Prop 2.1), eq:MV-fbsde_exp_lambda,
  thm:wp_bwd_imp (Thm 2.5, only for "the solution"), sec3:Theta-bar-in-SN,
  eq:error_law_Theta_bar_bwd_imp, assum:fbsde_discrete_exp (all items, via Prop 2.1)
- rmk:constant_dependence -> thm:error_reliable_discrete_exp, thm:stab_exp; also qualifies
  thm:time_error, thm:a_posterior_conts, cor:deep_bsde (Section 4)
- sec3:estimator-equivalent-to-error -> both theorems, thm:wp_bwd_imp

## 4. Risks

Suspect items that matter:

1. **Unstated adaptedness of the random coefficients** (Thm 3.1 step sec3:eff-A-isometry;
   Thm 3.2 via sec3:Theta-bar-in-SN and sec3:rel-recast). (H.1) says only "measurable", and
   (H.1)(3) gives adaptedness at (theta, mu) = (0, delta_0) alone. The proof of Thm 3.1 cites
   "the adaptedness of coefficients" (line 1785). Without it Thm 3.1 is false as stated: with
   W a +-sqrt(tau) random walk, b=f=g=0, xi_0=0 and sigma = L x sgn(dW_i) on [t_i, t_{i+1}),
   the solution is 0, hatX = 1 gives Err = 1 and E_pi = 1 + L^2 N T, so no C(T, L) works for
   all N (generator chosen per N; Theorem 3.1 says C depends only on T and L). The intended
   hypothesis is clear; the Lean statement must add it and the review must record that it is
   added. This should be raised against (H.1) in the sec2 inventory too.
2. **Notation clash in the recast step** (lines 2182-2195): data of Prop 2.1 named with the
   unbarred symbols and then "(phi, psi, gamma, eta) = 0". Only one reading is coherent
   (sec3:rel-recast); with it every hypothesis of Prop 2.1 is met, given item 1, the
   piecewise-constant extension of the sources to [0,T], and reading Prop 2.1's barred
   equation with initial datum bar xi_0 (the lambda-family prints X_0 = xi_0 only).
3. **Typos in Prop 2.1 met here**: bar xi_0 in L^2(F_0; R^m) (should be R^n); an unbalanced
   parenthesis in the b-term (line 1268). Missing expectation signs at lines 1741 and 2086,
   missing "[" at 2234. None changes the meaning.
4. **"the solution" in Thm 3.2** presupposes Thm 2.5; the proof uses only "a solution". The
   formal statement proved is "for every solution"; non-vacuity needs Thm 2.5.
5. **Constants.** Thm 3.1: C = C(T, L), independent of N, the approximation, xi_0, W, the
   dimensions; the proof supports this (given item 1). Thm 3.2: C and N_0 are independent of N
   and of the approximation; Remark 3.1 adds that C depends only on T, alpha, beta_1, beta_2,
   L, |G| and the pseudo-inverse norm, not on dimensions; nothing is said about N_0's
   dependence, and Prop 2.1 as stated fixes the generator before C and N_0. Remark 3.1 is a
   meta-claim resting on Prop 2.1's appendix proof; stating it formally means a uniform
   version of Prop 2.1 (C as an explicit function of these parameters).
6. **"Equivalence" sentence** (1631-1633) is unconditional in the text but holds only for
   N >= N_0. **"any time grid"** (1639) may assert nonuniform grids, never defined.
7. **Continuous vs discrete filtration** in S_N (see Modelling notes): affects which hat are
   quantified over; both readings are proved by the same argument for the discrete one.

Hardest to formalise:

- Thm 3.2 is short given Prop 2.1, but Prop 2.1 (appendix, ~1000 lines) is the real cost; the
  instantiation also needs measure-valued arguments of coefficients evaluated at laws of
  adapted processes, so P_2 and W2 must be in place.
- Thm 3.1 is elementary but needs a discrete martingale isometry with matrix-valued
  integrands and the conditional covariance condition, plus the strong-orthogonality
  cross-term lemma; these are reusable lemmas (also used by Prop 2.1).
- The estimator's expectations: decide extended-real vs integrability early; it affects
  every statement in this part.
