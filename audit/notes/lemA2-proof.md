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

## What the formal proof makes explicit (my reading)

Two typographical errors, with the intended expressions clear from the calculations that follow,
and two routine justifications the paper leaves implicit. None is an error of the lemma.

1. *Routine justification omitted* (`appA:lemA2:E-Phi-zero`): besides adaptedness (the
   corrected clause), the step needs the cross terms to be integrable. With adaptedness,
   `𝔼_i|H ΔW_i|² = τ|H|²` gives `H ΔW_i ∈ L²`, and its product with another `L²` variable is in
   `L¹` by Cauchy–Schwarz; the conditional mean then vanishes by the bilinear pull-out.
2. *Integrability justified explicitly in the formal proof*: the second generator is asked only
   (H.1)(3), so the Lean proof does not assume its terms at `Θ̄_i` square integrable; it splits
   on whether the right-hand side is finite, and when it is, every data term is square
   integrable. This is a proof technique, not evidence that an expectation of the printed proof
   is undefined: for solutions in `S_N` with adapted coefficients, the equations themselves
   force the effective drift and diffusion coefficients to be square integrable (from
   `𝔼|ΔX_i|² = τ²𝔼|A_i|² + τ𝔼‖B_i‖²`, first where the coefficients are bounded, then by monotone
   convergence), and likewise for the backward and terminal terms. No example with undefined
   expectations under the lemma's hypotheses is known.
3. *Typo* (`appA:lemA2:lambda-monotone`): the sentence says that `(b^λ, σ^λ, -f^λ)` satisfies
   (H.1)(1); in the form of (H.1)(1) the third coefficient enters as `f` (the minus sign is
   inside the inequality), so the triple meant is `(b^λ, σ^λ, f^λ)`; the inequality used
   afterwards is the right one. The sentence is for `λ ∈ [0, 1)`; the case `λ₀ = 1` is (H.1)(1)
   itself.
4. *Typo* (`appA:lemA2:summed`): the terms `𝔼[Ψ_i] + 𝔼[Σ_i]` stand outside the sum over `i` in
   the first line of the display.

None of these changes the statement. Hypotheses of the proposition that the proof does not use:
the measurability and (H.1)(3) of the second generator (its adaptedness suffices), (H.1)(3) of the
first, the rank condition (it matters later, to recover bounds on the variables themselves from bounds
on `G`-weighted quantities) and the conditions on `α, β₁, β₂` beyond nonnegativity.
