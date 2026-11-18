Lean: IsOutput57 ... l Pc j dW a b holds iff there are weights α, β : Fin (Pc+1) → Fin N → Fin K → ℝ
(N = rule57N j, K = rule57K j, Λ = rule57Λ l j) with α 0 ≡ 1/K, α(last) = a, β(last) = b, and for
every p : Fin Pc, IsPicardUpdate(α p, dW p, α (p+1), β (p+1)) with basis indicatorBasis 0 2 K.
Checked item by item against my reading:
- basis: index 0 is 1_{(-∞,0)} (γ_1), index K-1 is 1_{[2,∞)} (γ_K), index k in 1..K-2 is
  1_{[2(k-1)/(K-2), 2k/(K-2))} (γ_{k+1}); domain [x_min,x_max] = [0,2]. Matches.
- initial guess α^0_i = (1/K,...,1/K) for all i. Matches.
- P iterations p = 1..P (Lean p : Fin Pc, α p → α (p+1)). Matches; the output is the P-th.
- forward pass (5.4): picardPaths with yhat_i = (α^{p-1}_i)·γ, X_0 = x0, X_{i+1} = X_i - (1/cα)
  yhat_i(X_i) τ + σ dW_i^λ, samples dW p of iteration p. Matches.
- backward pass: y = extendedField cg (α^p·γ): y_N(x) = c_g x, y_i = α^p_i·γ. β^p_i minimises
  Σ_λ (dW_i^λ/τ · y_{i+1}(X_{i+1}^λ) - β·γ(X_i^λ))²; α^p_i minimises Σ_λ (y_{i+1}(X_{i+1}^λ) +
  τ(c_x X_i^λ + (h/cα)·Λ⁻¹Σ_λ' y_{i+1}(X_{i+1}^λ')) - α·γ(X_i^λ))². Targets use the current
  iteration's y_{i+1}, regressors the previous iteration's paths, c_x X_i (not X_{i+1}), plus sign,
  empirical mean of y_{i+1}(X_{i+1}). Matches.
- minimiser: each update is "is a minimiser" (≤ against every β, every α), i.e. any element of the
  argmin, as "∈ argmin" prints. The conditions for all i hold simultaneously; since the condition at
  i involves only α^p_{i+1} (fixed by the condition at i+1, with y_N fixed), this is the backward
  recursion i = N-1..0. Matches.
- output: (a, b) = (α^P, β^P), the weights of ŷ^P and ẑ^P; the evaluation (5.3) is built from them
  in lqTrueErr/lqRefErr (hybridX/Y/Z), with the evaluation Brownian motion. Matches.
- samples: dW : Fin Pc → Fin N → Fin Λ → ℝ, an arbitrary realisation; fresh samples per iteration
  and the reuse reading (dW p independent of p) are both instances. Covers both readings.
Edge: Pc = 0 (no iteration): Lean then has a = 1/K and b = β 0 unconstrained; the paper has P >= 1
(P = 5 or larger in the experiments) and no ẑ^0. Outside the paper's range. T/N with N >= 2 on
the rules' range; T > 0 is for the claim.
