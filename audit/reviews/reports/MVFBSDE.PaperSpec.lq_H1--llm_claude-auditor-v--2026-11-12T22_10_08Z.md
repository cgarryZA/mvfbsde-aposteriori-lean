### RSZ:sec5.1:H1-verification: MVFBSDE.PaperSpec.lq_H1
Pins: manuscript RSZ 2007.07731v3; project 1ab44cf27952e465062ed9c516e41279b1998fe1; hash ed839d34f480cba1ef5024aa34ecefe0 (pl-fp-v1:b86d7b1182b5e85cb9019f481cb4f70a37a0aa2bc143e6e0accef7a7f0de6e77); source source=RSZ:sec5.1:H1-verification@c4f2b0382119eacb8b0e70ef976497aca5d426a845bb6c1a425cfee6c05f5496
Reviewer: llm:claude-auditor-v (model, claude-auditor-v, self-declared); 2026-11-12T22:10:08Z; same model family as the author: unknown
Phase 1 specification (locked 2026-11-12T22:01:55Z):
# Reading: spec:MVFBSDE.PaperSpec.lq_H1 (Section 5.1, line 3294, verification of (H.1)) -- my interpretation

Common setting (my reading, Section 5.1, arXiv v3 lines 3265-3290). Equation (5.1) [subequations
(5.1a) forward, (5.1b) backward]: one-dimensional (n = m = d = 1) continuous-time MV-FBSDE driven
by a one-dimensional Brownian motion W on [0,T]:
  dX = -(1/c_a) Y dt + sigma dW, X_0 = x_0;  dY = -(c_x X + (hbar/c_a) E[Y_t]) dt + Z dW, Y_T = c_g X_T.
The paper states x_0, T, c_a, sigma, c_x, hbar > 0. It does NOT list c_g among the positive
constants (c_g is otherwise unrestricted in the printed text; the experiments use c_g = 0.3).
In the paper's generator notation (H.1 / eq. (1.1)): b(t,x,y,z,mu) = -y/c_a, sigma(...) = sigma
(constant), f(t,x,y,z,mu) = c_x x + (hbar/c_a) * (mean of the y-marginal of mu), g(x,nu) = c_g x,
xi_0 = x_0 (deterministic). The mean-field dependence is only through E[Y_t].
Equation numbers in Section 5 (counted in source order myself): (5.1) fbsde_lq, (5.2)
decouple_lq, (5.3) X^P, (5.4) X^{P-1}, (5.5) TrueError, (5.6) errorEstimate, (5.7) N,K,Lambda
choice, (5.8)-(5.12) Section 5.2.


## What the passage claims
For the generator of (5.1): IF -c_x + hbar^2/(4 c_a) < 0 THEN (H.1) holds, with the monotonicity
constants of (H.1)(1) taken as G = 1, alpha = c_g, beta_1 = 0, beta_2 = c_x - hbar^2/(4 c_a).
Hypotheses as printed: x_0, T, c_a, sigma, c_x, hbar > 0, c_g real (no sign printed), and the
displayed inequality. (H.1) in full (lines 919-1012) means, for n = m = d = 1:
- measurability of b, sigma, f, g (here deterministic continuous maps, trivial);
- (1) Monotonicity: G full rank (G = 1 fine), alpha >= 0, beta_1, beta_2 >= 0, alpha + beta_1 > 0,
  beta_1 + beta_2 > 0 (no extra condition since m = n), and for a.e. omega, all t, all
  Theta_i = (X_i,Y_i,Z_i) in L^2(F):
  E<b1-b2, G dY> + E<sig1-sig2, G dZ> + E<-f1+f2, G dX> <= -beta_1(E|G dY|^2 + E|G dZ|^2) - beta_2 E|G dX|^2,
  E<g(X1)-g(X2), G dX> >= alpha E|G dX|^2, with measure arguments the laws of Theta_i / X_i.
- (2) Lipschitz: exists L >= 0 with the stated bounds in (theta, W_2) for b, sigma, f and g.
- (3) Integrability: xi_0 in L^2(F_0), b(.,.,0,delta_0), sigma(...), f(...) in M^2, g(.,0,delta_0) in L^2(F_T).
Whether (H.1) is asserted "with these constants" or merely "holds": I read the sentence as asserting
(H.1) with exactly the listed constants (the weakest reading would be "(H.1) holds for some
constants"; see below, both fail for the same parameters).

## My check of the printed claim
Monotonicity LHS = -(1/c_a)E[dY^2] - c_x E[dX^2] - (hbar/c_a) E[dY] E[dX]; Young + Jensen gives
<= -(c_x - hbar^2/(4c_a)) E[dX^2], so the b/sigma/f inequality holds with beta_1 = 0 and the
given beta_2 > 0. The g-inequality is c_g E[dX^2] >= alpha E[dX^2], fine with alpha = c_g.
But the side conditions need alpha = c_g >= 0 and alpha + beta_1 = c_g > 0. So the printed claim
needs c_g > 0, which the paper does not state. Moreover, for c_g <= 0 (H.1) fails for ANY choice of
constants: sigma constant forces beta_1 = 0 (take dX = dY = 0, dZ != 0: 0 <= -beta_1 E dZ^2), then
alpha > 0 is needed and alpha G^2 <= c_g G^2 forces alpha <= c_g <= 0. So the printed statement,
read with c_g unrestricted (as printed), is false for c_g <= 0, under both the "with these
constants" and the "for some constants" readings. That is a printed claim omitting an assumption
(c_g > 0), not merely a gap.

## What a faithful refutation must look like
A Lean refutation is fair if it negates the printed implication with all printed hypotheses kept
(x_0, T, c_a, sigma, c_x, hbar > 0, -c_x + hbar^2/(4c_a) < 0) and only c_g <= 0 (e.g. c_g = 0 or
negative), and the conclusion is the full (H.1) with the stated constants (ideally also: for no
constants). It is a straw man if it adds a wrong reading of (H.1) (e.g. requiring beta_1 > 0, or
a strict inequality the paper does not print) or drops a printed hypothesis such as the parameter
inequality. Points to check in Lean: the measure-argument encoding of E[Y_t]; that the
monotonicity condition is quantified over all L^2 triples (not only solutions); the constraints
alpha >= 0, alpha+beta_1>0, beta_1+beta_2>0 and the m vs n clauses.

Comparison (verdict recorded 2026-11-12T22:08:56Z):
# Comparison: spec:MVFBSDE.PaperSpec.lq_H1 (clause "as printed", refuted by MVFBSDE.Acceptance.lq_H1)

Lean: ∀ x0 T cα s cx h cg, 0<x0, 0<T, 0<cα, 0<s, 0<cx, 0<h, -cx + h²/(4cα) < 0 → ∀ Ω P S
(Brownian setting, d=1), ∃ L, AssumptionH1 P S.filtration T (lqInit x0) (lqGenerator Ω cα s cx h cg)
1 cg 0 (cx - h²/(4cα)) L.

Matches my reading: the printed hypotheses exactly (the six positivity conditions of line 3283,
the parameter inequality; c_g unrestricted, as printed), the printed constants G = 1, α = c_g,
β₁ = 0, β₂ = c_x - h²/(4c_α), L existential, full (H.1).

(H.1) as encoded (read from `show`; I also read the source of `MemL2At`, which `show` prints with
its σ-algebra: `StronglyMeasurable[m] X ∧ MemLp X 2 P`, and `CoeffIntegrability` applies it with
`𝓕 t` / `𝓕 T` of `S.filtration`, the augmented right-continuous Brownian filtration with initial
σ-algebra): `AssumptionH1` = measurability ∧ monotonicity ∧ Lipschitz ∧ integrability.
- `MonotonicityConstants`: G full rank (rank = min m n), α, β₁, β₂ ≥ 0, α+β₁ > 0, β₁+β₂ > 0, and
  the m<n / m>n clauses: exactly the paper's side conditions (lines 931-937).
- `MonotonicityH1.coeff`/`terminal`: for every t ∈ [0,T] and all square-integrable X_i, Y_i, Z_i
  (MemLp 2 for the ambient σ-algebra = the paper's L²(F)), the two inequalities with inner
  products against Gᵀ δY, Gᵀ δZ, G δX and laws `law P Θ_i`, `law P X_i`: matches (2.2)/(H.1)(1).
  The paper's "for P-a.s. ω" in front of an inequality between expectations is dropped; it has no
  content for a deterministic generator (and is odd in the paper anyway).
- `LipschitzH1`: L ≥ 0, outside one null set, all t ∈ [0,T], `IsLipschitzW2 L` for b, σ, f, g on
  μ ∈ P₂: matches (H.1)(2).
- `IntegrabilityH1`: ξ₀ ∈ L²(𝓕_0); for every t, b, σ, f at (0, δ₀) in L²(𝓕_t); g(0, δ₀) ∈ L²(𝓕_T).
  The paper says M²(0,T), defined (line 806) as "F-adapted square integrable process": the
  per-t reading is a reading of that phrase (no joint measurability or ∫dt condition). For this
  deterministic, time-constant generator both readings hold trivially, so harmless here.
- `Generator.IsMeasurable`: for each t and μ ∈ P₂, joint measurability in (ω, θ) (σ-algebra the
  ambient one on Ω times Borel). The paper's "measurable functions" is unspecified; harmless here
  (the generator is constant in ω and continuous in θ).
- `lqGenerator`: b = -(1/c_α) y, σ = s (as 1×1 matrix), f = c_x x + (h/c_α) ∫ y' dμ, g = c_g x:
  matches (5.1) (with the mean term through the y-marginal of the joint law, as the paper's
  generator form requires). `lqInit x0` is the constant x_0. n = m = d = 1, G = 1.
- Ω : Type and ∀ over Brownian settings: the paper fixes one probability space; a universally
  quantified statement over all such settings is the natural closed form.


Is the refuted proposition the printed claim in its weakest reasonable reading? Yes. It keeps
every printed hypothesis and adds none; the conclusion fixes the constants the sentence names
("with G = 1, α = c_g, β₁ = 0 and β₂ = ..."). It fails for c_g ≤ 0 at the side conditions
α ≥ 0 and α + β₁ > 0, which the Lean states verbatim from the paper, so the refutation does not
depend on any encoding choice listed above. My own check (in the reading) shows more: for c_g ≤ 0
(H.1) fails with ANY constants (σ constant forces β₁ = 0; then α ≤ c_g ≤ 0), so even the weaker
"(H.1) holds for some constants" reading is false; the Lean refutes the reading as printed, which
is the right target. Not a straw man. The issue is an assumption the paper omits (c_g > 0), not
a Lean translation defect. The refutation needs some Brownian setting on some Ω : Type; its
proof exists (kernel-checked, standard axioms), so the universally quantified form is not
vacuously true.

Verdict: faithful with representation choices (the (H.1) encoding choices above, harmless here),
coverage full, basis direct.

Witness: —
Verdict: faithful with representation choices — Representation choices (each harmless for this unit):
1. (H.1)(3) M²(0,T) read as "for every t, L²(𝓕_t)" (the paper defines M² only as adapted square
   integrable processes); the coefficients at (0, δ₀) are constant here, so both readings hold.
2. Measurability read as joint (ω, θ) measurability for each t and μ ∈ P₂; the generator is
   constant in ω and continuous in θ, so any reasonable reading holds.
3. The paper's "for P-a.s. ω" in front of the expectation inequality of (H.1)(1) is dropped; it
   is void for a deterministic generator.
4. The statement quantifies over every probability space (Ω : Type) with a 1-d Brownian setting,
   in place of the paper's one fixed space; the claim does not depend on the space, and for the
   refutation one setting suffices (it exists).
5. 1×1 matrices and vectors for scalars (oneMat, oneVec, G = 1).

Coverage (recorded with the verdict): every clause, in one Lean statement
Disagreements with the author's review (shown 2026-11-12T22:09:25Z): No disagreement with the author's account (accounts/Section5.md, READINGS 65). One addition: for
c_g <= 0, (H.1) fails for this generator with any constants, not only with the printed ones
(sigma constant forces beta_1 = 0 by taking dX = dY = 0, dZ != 0; then alpha > 0 and alpha <= c_g).
So the refutation also holds under the weaker reading "(H.1) holds for some constants"; the
author's clause targets the printed reading, which is right.
