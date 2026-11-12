### RSZ:assum:fbsde_discrete_exp, RSZ:item:monotone_exp: MVFBSDE.MonotonicityH1.mk
Pins: manuscript RSZ 2007.07731v3; project 0e7b15c8643cb54f8926872c12acf0091a3aaf49; hash 9eeee771b58a3db90000000000000000 (pl-fp-v1:9fab75f49aa96681e66d3ef37050a32f4c9c833c2873bd9a67c781e96237fdec); source —
Reviewer: llm:claude-auditor-e (model, claude-auditor-e, self-declared); 2026-11-12T12:12:17Z; same model family as the author: unknown
Phase 1 specification (locked 2026-11-12T12:08:10Z):
Unit MonotonicityH1.mk: the constructor of the monotonicity predicate, read with it.

# Reading: monotonicity condition (H.1)(1) (my interpretation)

Given the generator and constants (G, alpha, beta_1, beta_2) as in the constants reading
(full rank, sign conditions), (H.1)(1) requires: for all t in [0,T] and all
Theta_i = (X_i, Y_i, Z_i) in L^2(F; R^n x R^m x R^{m x d}), i = 1, 2 (F the full sigma-algebra:
any square-integrable F-measurable random triple), with dX = X1 - X2, dY = Y1 - Y2, dZ = Z1 - Z2,
writing phi_i = phi(omega, t, Theta_i(omega), P_{Theta_i}) for phi = b, sigma, f:
  E<b_1 - b_2, G^* dY> + E<sigma_1 - sigma_2, G^* dZ> + E<-f_1 + f_2, G dX>
     <= -beta_1 (E|G^* dY|^2 + E|G^* dZ|^2) - beta_2 E|G dX|^2,                       (M1)
and, with g_i = g(omega, X_i(omega), P_{X_i}),
  E<g_1 - g_2, G dX> >= alpha E|G dX|^2.                                            (M2)
G^* is the transpose (n x m); G^* dZ is n x d; <.,.> on matrices is the trace (Frobenius) inner
product. P_{Theta} is the law of Theta (in P_2 since Theta is in L^2).
The prefix "for P-a.s. omega" is printed but the inequalities are between expectations, so it
has no content; I read (M1), (M2) as deterministic inequalities. (A reading that puts the
inequality pointwise in omega without expectations is not what is printed.)
(M2) does not involve t; it ranges over X_1, X_2 in L^2(F; R^n) (equivalently the X-components).
Well-definedness: the expectations need b_i etc. in L^2, which follows from (H.1)(2)-(3)
(if b(t,0,delta_0) is square integrable for every t); as a standalone condition the paper
silently assumes the expectations exist. A Lean version with totalised integrals (value 0 for
non-integrable integrands) agrees whenever (H.1)(2)-(3) hold; standalone it could differ.
t ranges over all of [0,T], not only grid times. Quantifier order: G, alpha, betas first
(exist), then for all t, Theta_1, Theta_2.

Comparison (verdict recorded 2026-11-12T12:11:34Z):
Unit MonotonicityH1.mk: the constructor, taking constants, coeff and terminal; judged with the predicate.

# Comparison: MonotonicityH1 (fields constants, coeff, terminal)

Lean: constants : MonotonicityConstants G α β₁ β₂; coeff: ∀ t ∈ [0,T], ∀ X_i, Y_i, Z_i with
MemLp · 2 P, with Θ_i = Triple.mk X_i Y_i Z_i,
∫<b(ω,t,Θ₁ω,law Θ₁) − b(ω,t,Θ₂ω,law Θ₂), Gᵀ(Y₁−Y₂)> + ∫<σ₁−σ₂, Gᵀ(Z₁−Z₂)> + ∫<−f₁+f₂, G(X₁−X₂)>
≤ −β₁(∫|Gᵀ δY|² + ∫|Gᵀ δZ|²) − β₂ ∫|G δX|²; terminal: ∀ X₁ X₂ ∈ L², α ∫|G δX|² ≤
∫<g(ω,X₁ω,law X₁) − g(ω,X₂ω,law X₂), G δX>.
Matches my reading term by term: signs, G^* as transpose (toEuclideanLin Gᵀ on vectors, left
multiplication by Gᵀ on m×d matrices giving n×d), trace inner product for σ (Mat is Euclidean over
index pairs), laws as push-forwards (law = Measure.map), t over [0,T], Θ_i over all
square-integrable F-measurable triples, the g-inequality over X_i ∈ L² without t, constants
first and the inequalities for all t, Θ. The printed "for P-a.s. ω" prefix is dropped, which is
my reading (the inequalities are between expectations).
Representation choices: (1) expectations are Bochner integrals, 0 for non-integrable
integrands; the paper's expectations are presupposed to exist. Under LipschitzH1 and
CoeffIntegrability (both in AssumptionH1, the only context (H.1)(1) appears in), |b(ω,t,Θ,P_Θ)|
≤ |b(ω,t,0,δ₀)| + L(|Θ| + W₂(P_Θ, δ₀)) with W₂(P_Θ,δ₀)² = E|Θ|², so every integrand is a product
of L² functions and integrable, and the integrals are the paper's expectations. (Measurability of
the integrands follows from IsMeasurable's sections.) Standalone, MonotonicityH1 with
non-integrable coefficients is a totalised statement the paper does not make, but it is never
used standalone in the paper. (2) Θ_i given by three MemLp components (AE-strongly measurable)
rather than one F-measurable triple: equivalent (a null modification changes neither the
integrals nor the law). (3) P is not required here to be a probability measure; the paper's P is.
Verdict: faithful with representation choices.

Witness: —
Verdict: faithful with representation choices — 1. Bochner integrals for expectations (value 0 if not integrable): harmless in the paper's
   context, since under (H.1)(2)-(3) all integrands are integrable (bound via the Lipschitz
   constant, the integrability at (0, δ₀) at each t, and W₂(P_Θ, δ₀)² = E|Θ|²).
2. Square-integrable triples as three MemLp components (a.e.-strongly measurable) instead of one
   F-measurable L² triple: equivalent up to null modification, which changes neither integrals
   nor laws.
3. The printed "for P-a.s. ω" before inequalities between expectations is omitted: it has no
   content there.
4. P a general measure here: the paper's P is a probability measure; for that P the statement is
   the paper's.

Coverage (recorded with the verdict): every clause, in one Lean statement
Disagreements with the author's review (shown 2026-11-12T12:11:45Z): none. READINGS.md rows 15-16 give the same choices (a.s. prefix dropped, components quantified with MemLp, Bochner integrals harmless under (H.1)(2)-(3) and row 12).
