# Second reading of the Section 4 findings (excerpt)

From the report of the reader asked to refute the findings on Theorem 4.2 and on the proof of
Proposition 4.1: the counterexample to the bound of the estimator by `ERR`, the status of the
other three inequalities, and a proof of Proposition 4.1 through Theorem 3.2. Not established
in Lean.

### Counterexample, fully explicit (mine)

Data: n = m = d = 1, T = 1, ξ_0 = 0, b ≡ 0, σ ≡ 1, f(t,x,y,z,μ) = x,
g(x, ν) = x + (1/2) sin x.
- (H.1)(1) with G = 1: the left side of the first inequality is E⟨−(δX), δX⟩ = −E|δX|², so it
  holds with β_1 = 0, β_2 = 1; (g(x_1) − g(x_2))(x_1 − x_2) ≥ (1/2)|x_1 − x_2|² pointwise because
  g' = 1 + (cos x)/2 ≥ 1/2, so α = 1/2. α + β_1 > 0, β_1 + β_2 > 0, m = n: no further condition.
- (H.1)(2): L = 3/2. (H.1)(3): trivially. (H.2): coefficients do not depend on t; take
  ω̄(s) = s (increasing, continuous, vanishes at 0).
- Solution: X = W; Y_t = E_t[g(W_T)] + W_t(T − t); Z exists and is square integrable.

Fix any N ≥ N_0 and K > 0. Triple: X̂_i = Ŷ_i = Ẑ_i = 0 for i ≤ N−1, Ŷ_N = 0, X̂_N = K
(deterministic). It is adapted, square integrable, constant on each [t_i, t_{i+1}), M ≡ 0: it is in
S_N^0.
- ERR does not depend on K: ERR = sup_{t∈[t_{N−1},T]}… evaluated against 0 only, i.e.
  ERR = max_t (E|W_t|² + E|Y_t|²) + E∫_0^T |Z_t|² dt < ∞ (whatever its value).
- R_π and ω̄(τ_N) do not depend on the triple.
- E_π ≥ forward residual at i = N−1 = E|K − 0 − Σ_j ΔW_j|² = E|K − W_T|² = K² + T.

So E_π ≥ K² while the right side is a constant independent of K; for K² > C(ω̄² + R_π + ERR) the
inequality fails, for every C and every N. The terminal term E|0 − g(K)|² also grows like K². The
same construction with Ŷ_N = K (terminal term and backward residual) works. **Confirmed.**

The printed proof (lines 2840–2997) fails exactly where the reader said: it bounds E_π by
C(max_{i∈N} E|δX_i|² + max_{i∈N} E|δY_i|² + A + B) (correct) and then bounds the i = N terms
E|X̂_N − X_T|², E|Ŷ_N − Y_T|² by ERR, which does not contain them (`sec4:thm42-step-summarize`).

### The other three inequalities (companion claims)

1. (4.reliable_T) with ERR_π: **holds**, for every N. The proof's own intermediate bound gives
   E_π ≤ C(max_{i∈N}E|δX_i|² + max_{i∈N}E|δY_i|² + max_i(E|A_i|² + E|B_i|²)); the maxima are
   ≤ ERR_π (its maximum runs over i ∈ N = {0,…,N}); A, B ≤ C(ω̄² + R_π + ERR) as printed (the
   step uses Θ̂_j only for j ≤ N−1, which ERR covers; Lipschitz in the measure via
   W_2² ≤ E|·|²); and ERR ≤ 2(ERR_π + R_π) (line 2788; checked: E|X_t − X̂_i|² ≤
   2E|X_t − X_i|² + 2E|X_i − X̂_i|², and E∫|Z_t − Ẑ_i|² ≤ 2E∫|Z_t − Z̄_i|² + 2E|Z̄_i − Ẑ_i|²τ).
   Note the printed proof does not state this route: it says "it suffices to prove (4.reliable_T)
   for ERR", which is the false one; the reduction itself (ERR-version implies ERR_π-version) is
   logically valid, so the ERR_π version is true but its printed proof passes through a false step.
2. (4.efficient_T) with ERR_π: holds for N ≥ N_0, given Theorem 3.2 (applied with M̂ = 0) and
   Proposition 4.1 (see G: it survives). The displayed chain at lines 2795–2836 is correct.
3. (4.efficient_T) with ERR: follows from 2 and ERR ≤ 2(ERR_π + R_π). Holds.

Corollary 4.3 uses only (4.efficient_T) and is unaffected by F.

### Proposal (mine)

Smallest change: in (4.reliable_T) replace ERR by ERR_π; or keep both inequalities with
ERR⁺ := ERR + E|X_T − X̂_N|² + E|Y_T − Ŷ_N|². Both directions then hold: reliable as above;
efficient because ERR⁺ ≤ ERR + ERR_π. A Lean statement "as printed" should be refuted by the
explicit counterexample above (any data satisfying (H.1)–(H.2) works; the one above is simplest).

---
### Is Proposition 4.1 true? Yes: a short repair (mine)

Let M̃_0 = 0, ΔM̃_i := ∫_{t_i}^{t_{i+1}} (Z_t − Z̄_i) dW_t, Z̄_i = τ^{-1}E_i∫Z_t dt.
- M̃ is a grid martingale and E_i[ΔM̃_i ΔW_i*] = E_i∫(Z_t − Z̄_i)dt = 0, so
  (X_{t_i}, Y_{t_i}, Z̄_i, M̃_i)_i (piecewise-constant extension) is in S_N under the grid reading
  (the same reading under which the scheme has solutions).
- Apply Theorem 3.2 to this 4-tuple. Its estimator (eq:error_law_exp, line 1540 ff.):
  initial term 0; terminal term 0 (Y_T = g(X_T, P_{X_T})); backward residual: since
  ∫Z dW = Z̄_iΔW_i + ΔM̃_i on each step, it equals Σ_{j≤i}∫(f(t_j, Θ̄_j, ·) − f(t))dt with
  Θ̄_j = (X_{t_j}, Y_{t_j}, Z̄_j); forward residual: Σ_{j≤i}[∫(b(t) − b(t_j,Θ̄_j,·))dt +
  ∫(σ(t) − σ(t_j,Θ̄_j,·))dW]. By Cauchy–Schwarz, the Itô isometry, (H.1)(2), (H.2) and
  W_2² ≤ E|·|², each is ≤ C Σ_j ∫ (ω̄(τ)² + E|Θ_t − Θ̄_j|²) dt ≤ C(ω̄(τ)² + max{T,1} R_π).
- Theorem 3.2 then gives, for N ≥ N_0, max_i(E|X_i − X^π_i|² + E|Y_i − Y^π_i|²) +
  Σ E|Z̄_i − Z^π_i|²τ + E|M̃_N − M^π_N|² ≤ C(ω̄² + R_π), and
  E|M^π_N|² ≤ 2E|M̃_N − M^π_N|² + 2Σ_i E∫|Z_t − Z̄_i|² dt ≤ C(ω̄² + R_π).
This is Proposition 4.1 with a constant of the same dependence (Remark 3.1). It needs only
Theorem 3.2 and the existence part of Theorem 2.5 (both Section 3, not using Appendix A.2), so it
is not circular. Its correctness is conditional on Theorem 3.2, which another verifier owns.

### Is Lemma A.3 itself true? Yes, given Theorem 3.2 (mine)

- For N ≥ N_0: the left side is ≤ ‖G‖²(α E|δX_N|² + β_2 T max_i E|δX_i|² + β_1(T max_i E|δY_i|² +
  Σ E|δZ_i|²τ)) ≤ C(ω̄² + R_π) by the repaired Proposition 4.1, which is below the right side.
- For N < N_0: τ ≥ T/N_0, so C τ^{1/2} Σ E[|δX_i|² + |δY_i|² + |δZ_i|²]τ dominates the sum
  terms of the left side once C ≥ ‖G‖² max(β_1, β_2)(N_0/T)^{1/2}; the remaining α E|GδX_N|²
  is bounded via δX_N = δX_{N−1} + ∫(b − b^π)dt + ∫(σ − σ^π)dW by
  C(E|δX_{N−1}|² + ω̄² + R_π + E|δΘ_{N−1}|²τ) with E|δX_{N−1}|², E|δΘ_{N−1}|² ≤
  (N_0/T)·Σ E|δΘ_i|²τ, again dominated. The constant depends on N_0, which by the proofs of
  Proposition 2.4 / Theorem 3.2 depends only on the constants of (H.1) (I have not re-verified that
  dependence).
So the printed inequality survives (with C depending on (H.1) and ε_1, ε_2), but **not by the
printed proof**.

### Proposal (mine)

Keep the statements of Lemma A.3 and Proposition 4.1; replace the proof of Proposition 4.1 by the
three-line reduction to Theorem 3.2 above (Lemma A.3 is then not needed for Proposition 4.1). For a
formalisation: state the cross-term facts precisely (only orthogonality to F_{t_i}-measurable
constant integrands is available), record the printed identity of `appA2:deltaY-identity` as false
with the example above, and prove Proposition 4.1 through Theorem 3.2.

---
