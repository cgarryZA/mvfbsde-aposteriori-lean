# Lemma 2.3: the proof

The clause "as printed" of `RSZ:lem:linear_existence` (`MVFBSDE.PaperSpec.linear_existence`)
is proved by `MVFBSDE.Acceptance.linear_existence`. Kernel checked is not reviewed: the
proposition's review (an AI reviewer of the author's family, accepted with
`--accept-same-family`) is of the statement, not of this proof.

## The construction

The formal proof follows the printed one in its two ingredients, a Riccati recursion and a
one-step orthogonal decomposition, but does not split into the cases `n ≥ m` and `m ≥ n` and
does not reduce to a square system. It makes the ansatz `Y_i = P_i X_i + p_i` with
`P_i ∈ ℝ^{m×n}` directly:

- `(I + τβ₁ P_{i+1} G^*) P_i = P_{i+1} + τβ₂ G`, `P_N = G`. Writing `G G^* = U diag(κ) U^*`
  (spectral theorem, `κ ≥ 0`), the solution is `P_i = U diag(r_i) U^* G` with scalar weights
  `r_N = 1`, `r_i = (r_{i+1} + τβ₂) / (1 + τβ₁ r_{i+1} κ) ≥ 0`, and
  `I + c P_{i+1} G^* = U diag(1 + c r_{i+1} κ) U^*` is invertible for every `c ≥ 0`
  (`MVFBSDE/RiccatiMatrix.lean`).
- `p_N = η`, `(I + τβ₁ P_{i+1} G^*) p_i = 𝔼_i[p_{i+1}] + τ (P_{i+1} φ_i + γ_i)`;
  `p_{i+1} = 𝔼_i[p_{i+1}] + q_i ΔW_i + ΔM_i` with `q_i = τ⁻¹ 𝔼_i[p_{i+1} ΔW_i^*]`
  (`MVFBSDE/OrthDecomp.lean`: `zPart`, `orthPart`; Bessel's inequality
  `τ 𝔼|q_i|² ≤ 𝔼|p_{i+1}|²` gives `q_i ∈ L²`; `𝔼_i[ΔM_i] = 0`, `𝔼_i[ΔM_i ΔW_i^*] = 0`).
- `(I + β₁ P_{i+1} G^*) Z_i = P_{i+1} ψ_i + q_i`; `X` forwards from `X_0 = ξ₀`;
  `M_k = ∑_{j<k} ΔM_j` (`MVFBSDE/LinearScheme.lean`).

The backward equation then holds at every `ω` (`backward_step_identity`), the forward one by
definition. `M` is a grid martingale strongly orthogonal to `W` (`Ms_martingale`,
`Ms_orthogonal`).

| printed step | Lean |
|---|---|
| `appA:linex:GGT-posdef`, `appA:linex:GTG-posdef` | `Riccati.posSemidef_mul_transpose`, `Riccati.κ_nonneg` (semidefinite suffices) |
| `eq:riccati_n>m`, `eq:P_i_n>m`, `eq:riccati_n<m` | `LinearScheme.rr`, `Pm`, `Pm_castSucc`, `Ainv_spec` |
| `eq:dp_n>m`, `eq:dp_n<m`, `appA:lit:bielecki2015` | `LinearScheme.pp`, `qq`, `RR`; `meanSq_zPart_le`, `condExp_orthPart`, `condExp_outer_orthPart` |
| `appA:linex:well-defined-n>m`, `appA:linex:defs-m>n` | `Binv_spec`, `Zs_memL2`, `Xs_memL2`, `Ys_memL2`, `Ms_memL2` |
| `appA:linex:Y-increment`, `appA:linex:backward-n>m`, `appA:linex:backward-m>n` | `backward_step_identity`, `sol_solvesLambda` |
| `eq:MV-fbsde_tilde_n>m`, `eq:MV-fbsde_tilde_m>n`, `appA:linex:barY-existence` | not needed (no reduction to a square system) |

## What the formal proof makes explicit (my reading)

No false step and no gap. The omissions are routine justifications:

1. *Routine justification omitted* (`eq:riccati_n<m`): "a straightforward inductive argument
   shows `P_i ∈ S^n_>`". The induction needs, as in the case `n ≥ m`, the further invariant that
   `P_i` commutes with `K = G^*G`; without it `(I + β₁τP_{i+1})⁻¹(P_{i+1} + β₂τK)` need not be
   symmetric. With it the argument of the first case applies verbatim.
2. *Routine justification omitted* (`eq:P_i_n>m`): `P_{i+1}K ∈ S^m_>` and `P_i ∈ S^m_>` use that a
   product of commuting symmetric positive definite matrices is symmetric positive definite;
   stated without proof, standard.
3. *Routine justification omitted* (`eq:dp_n>m`, `eq:dp_n<m`, cited to the literature): the
   "standard backward induction" for `(p, q, m)` is implicit in `p_i` (it appears in the driver),
   so each step inverts `I + τβ₁ P_{i+1} K`, invertible by the matrix step; and `q_i ∈ L²`
   needs a bound, here Bessel's inequality `τ𝔼|q_i|² ≤ 𝔼|p_{i+1}|²`.
4. *Routine justification omitted* (`eq:MV-fbsde_tilde_m>n`, the parenthesis "note that
   `G^*Ȳ = G^*Z̄ = G^*M̄ = 0`"): `G^*Ȳ` solves the backward equation with zero data, so it is a
   martingale with terminal value `0`; then `G^*Z̄ ΔW_i + G^*ΔM̄_i = 0` and the orthogonality
   give `G^*Z̄ = 0` and `G^*M̄ = 0`.
5. *Integrability and measurability justified explicitly in the formal proof*: `Z_i ΔW_i ∈ L²`
   for `Z_i ∈ L²(𝓕_{t_i})` (from `𝔼|Z_i ΔW_i|² = τ𝔼|Z_i|²`), the integrability of the outer
   products in the strong orthogonality, and the adaptedness of every constructed process.

None of these changes the statement. Hypotheses of the proposition the proof does not use: the
full rank of `G` (only `G G^*` positive semidefinite is used, so the case split is unnecessary),
`0 < n, m, d`, and the generator (multiplied by `λ = 0`). The proof establishes the grid
properties of Definition 2.1, the reading of `audit/FINDINGS.md` item 9.

## Reusable for Proposition 2.4

`MVFBSDE/OrthDecomp.lean`: for `m`, `w` with `𝔼[w | m] = 0`, `𝔼[w w^* | m] = cI`, `c > 0`, and
`Y ∈ L²`: `Y = 𝔼[Y | m] + zPart·w + orthPart` pointwise, `zPart` `m`-measurable and in `L²`
(`memLp_zPart`), `orthPart ∈ L²` (`memLp_orthPart`), measurable for any `m' ≥ m` making `Y`, `w`
measurable, with `𝔼[orthPart | m] = 0` and `𝔼[orthPart w^* | m] = 0`. `LinearScheme.Ms_martingale`
and `Ms_orthogonal` show the pattern for summing the remainders into a martingale strongly
orthogonal to `W`.
