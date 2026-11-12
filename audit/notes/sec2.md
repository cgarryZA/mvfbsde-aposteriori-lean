# Inventory digest: Section 2 (arXiv v3, lines 835-1514)

Source: `sec2.json` (45 entries: 8 formal, 12 proof-step, 13 definition, 3 literature,
2 part-of, 7 expository). All restatements and readings marked "mine" are this agent's.
Equation numbers are computed from the source (`\numberwithin{equation}{section}`): (2.1) scheme,
(2.2) monotonicity display, (2.3) lambda-family, (2.4) the display in the proof of Prop 2.4.

## 1. Entries

| key | number | kind | scope | one line |
|---|---|---|---|---|
| sec2:intro | - | text | expository | section announces well-posedness + stability |
| eq:MV-fbsde_exp | (2.1) | setting | definition | the discrete MV-FBSDE on pi_N |
| sec2:driving-martingale | - | setting | definition | W: L^2 F-martingale, E_i[dW dW^*] = tau I_d |
| sec2:random-coefficients | - | notation | definition | generator may depend on omega, omega suppressed |
| rmk:predictable | Remark 2.1 | remark | expository | container: PRP, KW, M = 0 |
| sec2:rmk21-no-prp | - | claim | formal | discrete martingales may lack the PRP |
| sec2:rmk21-kw | - | claim | literature | M from Kunita-Watanabe (Foellmer-Schied Thm 10.18) |
| sec2:rmk21-prp-M-zero | - | claim | formal | under PRP + generated filtration, M = 0 |
| assum:fbsde_discrete_exp | (H.1) | assumption | definition | standing assumption, constants G, alpha, beta_1, beta_2, L |
| sec2:H1-measurable | - | setting | definition | types; "measurable functions" |
| item:monotone_exp | (H.1)(1) | item | definition | monotonicity, over L^2 random vectors |
| item:lipschitz_exp | (H.1)(2) | item | definition | Lipschitz in (theta, mu) with W_2 |
| item:integrable_exp | (H.1)(3) | item | definition | xi_0, coefficients at (0, delta_0) square integrable |
| Remark-2.2 | Remark 2.2 | remark | expository | container |
| sec2:rmk22-provenance | - | claim | literature | (H.1) = (A.1) of Bensoussan et al. |
| sec2:rmk22-role | - | claim | part-of | (H.1) gives stability/well-posedness |
| sec2:rmk22-LQ | - | claim | expository | LQ / MFG linear systems satisfy (H.1) (no precise class) |
| sec2:rmk22-generalised | - | claim | literature | generalised monotonicity, future work |
| def:MV-fbsde | Definition 2.1 | definition | definition | container |
| sec2:space-SN | - | definition | definition | S_N, S_N^0 |
| sec2:strong-orthogonality | - | definition | definition | footnote: M W^* martingale |
| sec2:solution-notion | - | definition | definition | solution in S_N / S_N^0 |
| eq:MV-fbsde_exp_lambda | (2.3) | setting | definition | the lambda-family with sources |
| sec2:lambda1-implies | - | claim | formal | lambda = 1 well-posed => (2.1) well-posed |
| sec2:stability-motivation | - | text | expository | Prop 2.1 extends Bensoussan Thm 5 |
| thm:stab_exp | Prop 2.1 | proposition | formal | stability estimate (proof: appendix 4738-5206) |
| cor:uniqueness_bwd_imp | Cor 2.2 | corollary | formal | at most one solution, N >= N_0 |
| sec2:cor22-step1/2 | - | proof-step | proof-step | RHS = 0; LHS = 0 gives equality |
| sec2:lemma23-intro | - | text | expository | lead-in |
| lem:linear_existence | Lemma 2.3 | lemma | formal | existence at lambda = 0, all N (proof: appendix 5211-5418) |
| sec2:lemma23-commentary | - | text | expository | Riccati / KW description of proof |
| sec2:moc-intro | - | text | part-of | c independent of lambda_0 |
| prop:moc_bwd_imp | Prop 2.4 | proposition | formal | continuation step lambda_0 -> lambda_0 + c_0 |
| sec2:p24-norm | - | proof-step | proof-step | S_N Banach under the norm |
| sec2:p24-sources | - | proof-step | proof-step | map I and perturbed sources (typo in gamma^c) |
| sec2:p24-welldefined | - | proof-step | proof-step | I well defined (adaptedness gap) |
| sec2:p24-stab | - | proof-step | proof-step | first inequality from Prop 2.1 |
| sec2:p24-lip | - | proof-step | proof-step | second inequality c^2 C (constant renamed) |
| sec2:p24-contraction | - | proof-step | proof-step | c_0 = 1/sqrt(2C) |
| sec2:p24-fixedpoint | - | proof-step | proof-step | fixed point solves lambda_0 + c family |
| thm:wp_bwd_imp | Thm 2.5 | theorem | formal | unique solution of (2.1) for N >= N_0 |
| sec2:t25-step1/2/3 | - | proof-step | proof-step | lambda = 0; continuation; lambda = 1 |

All nine numbered statements of the section are in `check-zero.json` with matching numbers and
ids. Proofs of Prop 2.1 and Lemma 2.3 are left to the appendix agent (`proof.outline` null).

## 2. Modelling notes (what a Lean formalisation must define, and the open choices)

**Probability space and filtration.** Complete (Omega, F, P), complete right-continuous
filtration (F_t) on [0,T], larger than the filtration of W (it carries independent simulated
paths). Only the grid sigma-algebras F_{t_i} are used in Section 2 under the discrete reading
below; a formaliser can take a discrete filtration (F_{t_i})_{i <= N} indexed by i.

**Grid.** pi_N uniform, t_i = i T / N, tau_N = T/N; E_i = E[. | F_{t_i}];
Delta U_i = U_{t_{i+1}} - U_{t_i}.

**Driving martingale W.** R^d-valued, square integrable, F-martingale, possibly piecewise
constant, with E[Delta W_i Delta W_i^* | F_{t_i}] = tau_N I_d a.s. for every i < N (conditioning on
the full filtration at grid times; no independence of increments, no Gaussianity). Choices:
- **W depends on N** (my reading): the condition is stated for the fixed N, and a piecewise-constant
  W cannot satisfy it on all finer grids, while the results quantify over N >= N_0. Model as a
  family W^{(N)}; say whether N_0, C are uniform in that family (the statements are silent; the
  proofs only use E_i[Delta W] = 0 and the covariance identity, so uniformity is plausible).
- Only the grid values of W matter; model W as (W_i)_{i <= N}, a discrete martingale.

**Generator.** b, sigma, f : Omega x [0,T] x R^n x R^m x R^{m x d} x P_2(R^{n+m+md}) -> R^n,
R^{n x d}, R^m; g : Omega x R^n x P_2(R^n) -> R^m; "measurable". Laws are P-laws of the joint
random vector (not conditional laws). Choices:
- **Adaptedness in omega is missing.** Required (my reading of intent): omega -> phi(omega, t,
  theta, mu) is F_t-measurable for each (t, theta, mu), phi = b, sigma, f; g F_T-measurable.
  Without it Theorem 2.5 and Prop 2.4 are false (counterexample in `sec2:H1-measurable`:
  b = -y + eps 1_{W_T > 0} x). Any faithful Lean statement must either add this hypothesis and
  record it as an addition, or state the printed version and refute it.
- Sigma-algebra on P_2: Borel of W_2 (unstated).

**(H.1)(1) monotonicity.** Full-rank G in R^{m x n}; alpha, beta_1, beta_2 >= 0;
alpha + beta_1 > 0; beta_1 + beta_2 > 0; if m < n then beta_1 > 0; if m > n then alpha > 0 and
beta_2 > 0. Inequalities between **expectations**, quantified over all t in [0,T] and all
F-measurable square-integrable random vectors Theta_1, Theta_2 (not points; not
F_t-measurable ones only). The prefix "for P-a.s. omega" is meaningless for an inequality of
numbers: drop it. Roles: G maps between the X- and Y-spaces; beta_1 gives coercivity in
(G^* dY, G^* dZ) from (b, sigma); beta_2 coercivity in G dX from -f; alpha coercivity of g.
The case split ensures that whichever of x or (y, z) lives in the larger space is controlled.
Matrix inner products are trace inner products.

**(H.1)(2) Lipschitz.** One null set for all arguments; |.| Euclidean/Frobenius; W_2 on the
joint space. **(H.1)(3) integrability.** xi_0 in L^2(F_0; R^n) is part of (H.1); coefficients at
(0, 0, 0, delta_0) adapted and square integrable at every grid time (M^2 is not defined precisely:
take "F_t-measurable and E|.|^2 < inf for every t"); g(., 0, delta_0) in L^2(F_T). delta_0 is used
both on R^{n+m+md} and on R^n.

**Solution space S_N.** 4-tuples (X, Y, Z, M) of adapted square-integrable processes, constant on
[t_i, t_{i+1}), M_0 = 0, M a martingale strongly orthogonal to W (M W^* a martingale). Choices:
- **Model as grid sequences** indexed by {0..N} (X, Y, M) and **{0..N-1} for Z**. Z_N enters
  neither (2.1), nor the S_N norm, nor Prop 2.1's left side; if Z_N is a coordinate, uniqueness
  (Cor 2.2, Prop 2.4, Thm 2.5) is false and the S_N "norm" is a seminorm.
- **Martingale = discrete martingale on the grid** (M_i)_i w.r.t. (F_{t_i})_i; strong orthogonality
  then is E_i[Delta M_i Delta W_i^*] = 0. The continuous-time reading (M an F-martingale on
  [0,T] constant between grid times) makes Theorem 2.5 false when W is Brownian with its own
  filtration (M is forced to vanish; counterexample in `sec2:space-SN` with g = x + eps sin x).
- Square integrability needed at t_N too (X_N, Y_N, M_N appear in the norms).
- Equality is a.s.; S_N should be a space of a.s.-classes for the Banach argument.

**The lambda-family (2.3).** For lambda in [0,1]: b^lambda = (1-lambda) beta_1 (-G^* y) +
lambda b, sigma^lambda = (1-lambda) beta_1 (-G^* z) + lambda sigma, f^lambda = (1-lambda) beta_2 G x
+ lambda f (entering with a minus sign), g^lambda = (1-lambda) G x + lambda g, plus additive
sources phi, psi, gamma (adapted L^2 at grid times) and eta in L^2(F_T); X_0 = xi_0. At
lambda = 0 the coefficient monotonicity holds with constants (beta_1, beta_2, 1); for general
lambda with min(1, alpha) for g (cf. Lemma A.2). Prop 2.1 uses the family with a second
generator but the same G, beta_1, beta_2. The source processes only matter at grid times.

**What N_0, C, c_0 depend on.** Prop 2.1: N_0 and C exist after the generator is fixed (so as
printed may depend on it, on T and on the setting), and are uniform in N >= N_0, lambda_0,
sources, xi_0, the barred generator and the solutions. Prop 2.4's proof asserts C depends only
on (H.1)'s constants, which Prop 2.1 does not state; c_0 is claimed to depend only on
T, L, G, alpha, beta_1, beta_2. The theorem chain only needs c_0 independent of lambda_0,
which follows from Prop 2.1's quantifier order. Recommend: state Prop 2.4 as
"exists c_0 > 0, forall N >= N_0, forall lambda_0 in [0,1), hypothesis -> conclusion" and
record the stronger dependence claim as a separate meta-claim (not formal).

**Proof of Prop 2.4, perturbed sources** (checked term by term, mine):
phi^c = c(beta_1 G^* y + b) + phi-bar: correct. psi^c = c(beta_1 G^* z + sigma) + psi-bar:
correct. eta^c = c(-G x_N + g) + eta-bar: correct. gamma^c is printed as c(-beta_2 G z_i + f) +
gamma-bar: **typo, must be -beta_2 G x_i** (G z_i is ill-typed unless n = m and d = 1). With x_i,
substituting the fixed point (x,y,z) = (X,Y,Z) turns the lambda_0 system into exactly the
lambda_0 + c system with the original sources; uniqueness follows because every solution of the
lambda_0 + c family is a fixed point (by uniqueness at lambda_0; not written). The second
inequality holds with a renamed constant C K, K = K(G, beta_1, beta_2, L, T).

## 3. Dependency order (edges "A -> B": B uses A)

- sec2:driving-martingale, sec2:random-coefficients, assum:fbsde_discrete_exp -> eq:MV-fbsde_exp
- sec2:space-SN, sec2:strong-orthogonality, sec2:solution-notion -> def:MV-fbsde
- eq:MV-fbsde_exp, item:monotone_exp -> eq:MV-fbsde_exp_lambda
- eq:MV-fbsde_exp_lambda -> sec2:lambda1-implies
- def:MV-fbsde, sec2:strong-orthogonality -> sec2:rmk21-prp-M-zero
- assum:fbsde_discrete_exp, def:MV-fbsde, eq:MV-fbsde_exp_lambda -> thm:stab_exp
- lemma:stab_a_priori_exp, lemma:gronwall (appendix) -> thm:stab_exp
- thm:stab_exp -> cor:uniqueness_bwd_imp
- sec2:rmk21-kw (literature), sec2:driving-martingale -> lem:linear_existence
- thm:stab_exp, item:lipschitz_exp, item:integrable_exp -> prop:moc_bwd_imp
- (intro, line 829) W_2^2 <= E|X_1 - X_2|^2 -> sec2:p24-lip
- cor:uniqueness_bwd_imp, lem:linear_existence, prop:moc_bwd_imp, sec2:lambda1-implies
  -> thm:wp_bwd_imp
- Later sections (outside this part) use thm:stab_exp with lambda_0 = 1 and thm:wp_bwd_imp.

## 4. Risks

Most important (each makes a printed claim false or vacuous under a literal reading):
1. **Coefficients not adapted in omega** (`sec2:H1-measurable`): Thm 2.5 and Prop 2.4 false as
   printed; explicit counterexample. Needs an added progressive-measurability hypothesis.
2. **Martingale in continuous time** (`sec2:space-SN`): with W Brownian and its filtration,
   Thm 2.5 false; explicit counterexample. The discrete reading must be chosen explicitly.
3. **Z_N free** (`sec2:space-SN`): uniqueness in Cor 2.2 / Prop 2.4 / Thm 2.5 false, Prop 2.4's
   hypothesis never holds, the S_N norm degenerates. Index Z by {0..N-1}.
4. **gamma^c typo** in Prop 2.4's proof (z_i for x_i): with the printed term the fixed point
   solves a different equation; corrected, the proof works.
5. **Prop 2.1 b-term parenthesis** (line 1268): one reading is false at lambda_0 = 0
   (counterexample in `thm:stab_exp`); take lambda_0 (b - b-bar) + phi - phi-bar. Both readings
   agree in every later use (lambda_0 = 1, or b = b-bar).
6. **xi-bar_0 in L^2(F_0; R^m)** (line 1233; also Lemma A.2 line 4211): must be R^n.
7. **Dependence of constants**: Prop 2.1 does not record that C depends only on (H.1)'s
   constants, but Prop 2.4 relies on it for its c_0 claim; only lambda_0-independence is needed.
8. **W depends on N** (`sec2:driving-martingale`): needed for piecewise-constant W; uniformity of
   N_0, C over the family unstated.
9. Smaller: "for P-a.s. omega" in front of an expectation inequality; M^2 integrability not
   defined (pointwise in t vs integrated); delta_0 used on two spaces; c_0 in (0,1) needs 2C > 1;
   Remark 2.1's PRP example (Bernoulli) is right for d = 1 only; Remark 2.1's Z_i has the wrong
   dimension (R^m instead of R^{m x d}).

Hardest to formalise:
- **Prop 2.1** (appendix, ~470 lines + Lemma A.2): energy estimates with conditional
  expectations, Young inequalities with tuned epsilons, the G/G^* case split on m vs n, and a
  discrete Groenwall; laws and W_2 of random vectors on a product space.
- **Lemma 2.3** (appendix): discrete Riccati recursion with SPD solutions by induction and the
  discrete Kunita-Watanabe projection; needs matrix analysis and conditional expectations of
  matrix-valued products.
- **Prop 2.4**: completeness of S_N (closed subspace of a product of L^2 spaces with
  martingale/orthogonality constraints) and the Banach fixed point; moderate once S_N is modelled
  as grid sequences of L^2 classes. Mathlib has `ContractingWith` and `Lp`; laws on
  P_2 with W_2 are not in Mathlib in usable form (Wasserstein distance would need to be defined,
  or only the bound W_2(Law U, Law V) <= ||U - V||_{L^2} used as an interface).
- **Thm 2.5**: a finite induction; easy given the others.
