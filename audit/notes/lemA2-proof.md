# Lemma A.2 with adapted coefficients: the proof

The clause "with adapted coefficients" of `RSZ:lemma:stab_a_priori_exp`
(`MVFBSDE.PaperSpec.lemma_stab_a_priori_exp_adapted_uniform`) is proved by
`MVFBSDE.Acceptance.lemma_stab_a_priori_exp_adapted_uniform`, with the constant
`aprioriConstant G β₁ β₂ L = ‖G‖²(2β₁²‖G^*‖² + 8L²) + 2β₂²‖G‖² + 8L² + 1` (spectral norms),
a function of `G, β₁, β₂, L` only. The clause "as printed" is untouched (no `accept`). Kernel
checked is not reviewed: the proposition has no current review.

## Printed steps and the lemmas that carry them

| printed step | Lean |
|---|---|
| `eq:delta_X_lambda`, `eq:delta_Y_lambda` | `hfwd`, `hbwd` in `stabAprioriEstimate_of_adapted` |
| `appA:lemA2:product-rule` … `appA:lemA2:E-increment` | `integral_inner_step`, `integral_inner_G_step` |
| `appA:lemA2:orthogonality` | `condExp_outer_increment_eq_zero` |
| `appA:lemA2:E-Phi-zero` | `integral_inner_eq_zero_of_condExp` (five uses in `integral_inner_step`) |
| `appA:lemA2:cond-covariance-trace` | the term `⟨K^*z, ΔW ΔW^* - τI⟩` in `integral_inner_step` |
| `appA:lemA2:lambda-monotone`, `appA:lemA2:summed` | `integral_lambda_monotone`, `Fin.sum_succ_sub_castSucc` |
| `appA:lemA2:terminal`, `appA:lemA2:min` | `hterm`, `hIN`, `hreal` |
| `appA:lemA2:young` | `inner_le_young`, `step_integrand_le` |
| `appA:lemA2:Sigma-bound`, `appA:lemA2:lipschitz-delta` | `step_integrand_le`, `integral_drift_sq_le`, `lipschitz_diff_bound` |
| `appA:lemA2:conclude` | `step_bound`, `stabAprioriEstimate_of_adapted` |

Modules: `MVFBSDE/Stability.lean`, `MVFBSDE/AprioriBound.lean`, `MVFBSDE/AprioriTheorem.lean`.

## Where the printed proof needs more (my reading)

1. `appA:lemA2:E-Phi-zero`: besides adaptedness (the corrected clause), the step needs the
   cross terms to be integrable, which the proof does not address: a term such as
   `⟨G σ ΔW_i, δY_i⟩` is a product of three square-integrable factors. It is integrable because
   `σ ΔW_i` is square integrable (`𝔼_i|H ΔW_i|² = τ|H|²`); the conditional mean then vanishes by
   the bilinear pull-out, with no truncation.
2. Integrability of the second generator's terms. The second generator satisfies only
   (H.1)(3), with no Lipschitz condition, so `b̄, σ̄, f̄` at `Θ̄_i` and `ḡ(X̄_N)` need not be square
   integrable, and the expectations in `eq:exp_Psi`, `eq:exp_Sigma` may be undefined. The proof
   is completed by a case split: if the right-hand side is infinite there is nothing to prove;
   otherwise every data term `λ₀(ĥ - h̄) + δ(source)` is square integrable.
3. `appA:lemA2:lambda-monotone` says that `(b^λ, σ^λ, -f^λ)` satisfies (H.1)(1). In the form of
   (H.1)(1) the third coefficient enters as `f` (the minus sign is inside the inequality), so the
   triple meant is `(b^λ, σ^λ, f^λ)`; the inequality used afterwards is the right one. The sentence
   is for `λ ∈ [0, 1)`; the case `λ₀ = 1` is (H.1)(1) itself.
4. In `appA:lemA2:summed` the terms `𝔼[Ψ_i] + 𝔼[Σ_i]` stand outside the sum over `i` in the first
   line of the display; a typo.

None of these changes the statement. Hypotheses of the proposition that the proof does not use:
the measurability and (H.1)(3) of the second generator (its adaptedness suffices), (H.1)(3) of the
first, the rank condition and the conditions on `α, β₁, β₂` beyond nonnegativity.
