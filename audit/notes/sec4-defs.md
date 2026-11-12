# Section 4: the definitions (library `MVFBSDEContinuous`)

The Lean definitions of Section 4 of arXiv v3 and what they rest on. The readings are rows 43–58
of `audit/READINGS.md`; the inventory clauses are the `definition` clauses of the eight Section 4
definition entries of `audit/claims.json`. Nothing here is reviewed.

## Modules

| module | declarations | paper |
|---|---|---|
| `Setting` | `BrownianSetting` (`motion`, `initial`, `initial_le`, `indep_initial`), `rawFiltration`, `filtration`, `W`, `gridW`; `isBrownianFiltration`, `isRightContinuous_filtration`, `isDrivingMartingale_gridW` | setting, l. 2373–2379 |
| `Ito` | `extendByZero`, `IsItoIntegrand`, `BrownianSetting.itoIntegral`; `IsItoIntegrand.measurable_entry`, `.progressive_entry`, `.lintegral_entry_lt_top` | the integrals of (1.1) |
| `Equation` | `InM2`, `tripleProcess`, `SolvesMVFBSDE`, `TimeRegularity`; `timeRegularity_of_const` | (1.1), (H.2) |
| `Error` | `zBar`, `errCont` (`ERR`), `errGrid` (`ERR_π`), `pathRegularity` (`R_π`); `errGrid_self`, `errCont_const`, `pathRegularity_const_XY` | l. 2480–2590 |
| `DeepBSDE` | `Trial`, `trialFamily`, `LinearGrowth`, `Trial.Admissible`, `deepState`, `deepX`, `deepY`, `deepZ`, `deepTuple`, `terminalLoss`; `increment_deepX`, `increment_deepY` | l. 3031–3089 |

All in namespace `MVFBSDE`. `#print axioms` of every theorem above (and of `itoIntegral`,
`SolvesMVFBSDE`, `condExp_euclidean_ae_eq`): `propext, Classical.choice, Quot.sound`; this covers
the LevyStochCalc proof chain behind the Itô integral and the filtration lemmas.

## The bridge

`BrownianSetting.isDrivingMartingale_gridW (hT : 0 < T) N` : `IsDrivingMartingale P S.filtration
T N (S.gridW T N)`, for the same filtration the continuous equation uses. It gives
`𝔼_i[ΔW_i] = 0` (the martingale field; `IsDrivingMartingale.condExp_increment` in
`MVFBSDE/CondExp.lean`) and `𝔼_i[ΔW_i ΔW_i^*] = τ_N I_d` entry by entry. Route:
- diagonal entries: `W^l` is Brownian for `𝔽` (`isBrownianFiltration`: LevyStochCalc's
  `isBrownianFiltration_natural` for the joint natural filtration, `of_le_sup` with `𝓕₀`,
  `IsBrownianFiltration.rightCont`, `isBrownianFiltration_augFiltration`), then
  `condExp_indep_eq` and the Gaussian second moment;
- off-diagonal entries (`condExp_increment_mul_of_ne`): LevyStochCalc gives the independence of
  `𝓕_s` from the increments of each coordinate separately, not jointly. For `k ≠ l`,
  `coordFiltration l r = 𝓕^{W^l}_r ⊔ σ(W^i : i ≠ l) ⊔ 𝓕₀` is a filtration for which `W^l` is
  Brownian (`isBrownianFiltration_coord`, from `indep_iSup_sigmaBrownian_ne` and
  `indep_sup_left_of_indep`), its augmented right-continuous version `bigFiltration l` contains
  `𝓕_s` and `ΔW^k`, so `𝔼[ΔW^k ΔW^l | bigFiltration l s] = ΔW^k 𝔼[ΔW^l] = 0` and the tower
  property gives the entry.

## LevyStochCalc API used

`Multidim.MultidimBrownianMotion` (`W`, `components_independent`),
`MultidimBrownianMotion.naturalFiltration`, `.naturalFiltration_apply`,
`.naturalFiltration_le_iSup_sigmaBrownian`, `.isBrownianFiltration_natural`,
`MultidimBrownianMotion.stochasticIntegral`; `sigmaBrownian`, `sigmaBrownian_le`,
`naturalFiltration_le_sigmaBrownian`, `comap_increment_le_sigmaBrownian`,
`indep_iSup_sigmaBrownian_ne`; `IsBrownianFiltration` (`measurable`, `indep_future`, `.indep`,
`.of_le_sup`, `.rightCont`, `.condExp_eq`, `.condExp_increment_eq_zero`,
`isBrownianFiltration_natural`); `augFiltration`, `le_augFiltration`,
`isBrownianFiltration_augFiltration`, `isRightContinuous_augFiltration`;
`Probability.indep_sup_left_of_indep`, `Probability.ProgressivelyMeasurable`;
`Martingale.naturalFiltration`, `Martingale.brownianMotion_memLp_2`,
`Martingale.brownianMotion_sq_integrable`, `Martingale.gaussianReal_second_moment`;
`BrownianMotion.increment_gaussian`, `measurable_eval`. No `Driver`, `BSDEJ` or `Poisson` module.

## Choices (details in READINGS rows 43–58)

- No completeness of `P` (row 43); `𝔽` = null-set augmentation of the right-continuous version of
  `𝓕₀ ⊔ σ(W_s : s ≤ t)` (row 45).
- `ℳ²` for continuous processes: adapted, jointly measurable, `𝔼∫_0^T|U|² < ∞` (row 47); `Z` and
  `σ(Θ)` progressively measurable on `[0,T]` (row 48); integrands extended by zero outside
  `[0,T]`, the library's every-horizon conditions derived (row 49).
- (1.1) for each `t ∈ [0,T]` almost surely; drift and driver a.s. integrable as part of being a
  solution (row 50); existence and uniqueness not formalised, solutions are hypotheses (row 51).
- (H.2): `ρ : [0,∞] → [0,∞]` monotone (row 52).
- `ERR`: `i < N`, closed steps, `X̂_N, Ŷ_N` never enter; `ERR_π`: grid points `0..N` (rows 53–54).
- Deep BSDE: `Ẑ_i` for `i < N` only, no `argmin`, families arbitrary sets (rows 57–58).

## What remains

- Statements (PaperSpec) of Proposition 4.1, Theorem 4.2 (with the `ERR` clause refuted and the
  `ERR_π` one), Corollary 4.3, Remarks 4.1 and 4.3.
- A witness of `SolvesMVFBSDE` for vacuity checks needs a solution of some (1.1), for example a
  decoupled linear one (`X = ξ₀ + W`, explicit `Y, Z`), which needs facts about the Itô
  integral of deterministic or simple integrands; not done.
- Not proved: that the right-continuous version is not needed (Blumenthal), that `zBar` is
  `𝓕_{t_i}`-measurable and in `L²` for `Z ∈ IsItoIntegrand`, that the deep BSDE output lies in
  `𝒮_N^0` (Cor. 4.3's first step).
- Definition reviews of all the declarations above.
