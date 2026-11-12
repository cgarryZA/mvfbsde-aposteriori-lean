### RSZ:sec5.1:H1-verification: MVFBSDE.PaperSpec.lq_H1_pos_cg
Pins: manuscript RSZ 2007.07731v3; project 1ab44cf27952e465062ed9c516e41279b1998fe1; hash ed839d34f480cba15a1618fd9de81050 (pl-fp-v1:3d9d25a317a938ca98e6ca5c707111376f58f8f2ab29dbf9a38df620f21c03c3); source source=RSZ:sec5.1:H1-verification@c4f2b0382119eacb8b0e70ef976497aca5d426a845bb6c1a425cfee6c05f5496
Reviewer: llm:claude-auditor-v (model, claude-auditor-v, self-declared); 2026-11-12T22:10:08Z; same model family as the author: unknown
Phase 1 specification (locked 2026-11-12T22:01:55Z):
# Reading: spec:MVFBSDE.PaperSpec.lq_H1_pos_cg (corrected form of the line-3294 claim) -- my interpretation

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


The passage is the same as for lq_H1 (verification of (H.1) for (5.1)). As I read lq_H1, the
printed claim is false for c_g <= 0 (alpha = c_g must satisfy alpha >= 0 and alpha + beta_1 > 0 with
beta_1 = 0; and sigma constant forces beta_1 = 0 for any constants). The correction I expect: add
c_g > 0 to the printed hypotheses (x_0, T, c_a, sigma, c_x, hbar > 0 and -c_x + hbar^2/(4c_a) < 0)
and conclude (H.1) in full -- measurability, monotonicity (1) with G = 1, alpha = c_g, beta_1 = 0,
beta_2 = c_x - hbar^2/(4c_a), together with alpha >= 0, beta_i >= 0, alpha+beta_1 > 0,
beta_1+beta_2 > 0, the inequalities for all L^2 triples and a.e. omega, all t; (2) Lipschitz with
some L; (3) integrability, including xi_0 = x_0 in L^2(F_0).
My check: it holds (Young: |(hbar/c_a)E dY E dX| <= (1/c_a)(E dY)^2 + hbar^2/(4c_a)(E dX)^2, then
Jensen). Lipschitz: |E^mu1 y - E^mu2 y| <= W_1 <= W_2; L = max(1/c_a, c_x + hbar/c_a, c_g) works.
Integrability: b(0,delta_0) = 0, sigma constant, f(0,delta_0) = 0, g(0) = 0.
A faithful correction adds only c_g > 0 (c_g >= 0 would not suffice: c_g = 0 still fails). An
addition beyond c_g > 0 would make it narrower.

Comparison (verdict recorded 2026-11-12T22:08:56Z):
# Comparison: spec:MVFBSDE.PaperSpec.lq_H1_pos_cg (clause "with c_g > 0", corrects "as printed")

Lean: the as-printed statement with exactly one added hypothesis 0 < cg; same conclusion
AssumptionH1 ... 1 cg 0 (cx - h²/(4cα)) L, ∃ L. That is the correction I wrote down before
seeing the Lean: c_g > 0 (c_g ≥ 0 would not do). Nothing else is added.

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


Relative to the printed sentence it is narrower by c_g > 0, by design: it is the corrected clause
beside the refutation of the printed one, and c_g > 0 is necessary (lq_H1). As the correction it
is faithful. A witness for the hypotheses is recorded (lq_H1_pos_cg_hypotheses), so it is not
vacuous; the experiment's parameters also satisfy them.

Verdict: faithful with representation choices (as listed), coverage full (of the corrected
claim), basis direct.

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
Disagreements with the author's review (shown 2026-11-12T22:09:25Z): none
