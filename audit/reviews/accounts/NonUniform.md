## The footnote on non-uniform time steps (`MVFBSDE/PaperSpec/NonUniform.lean`): the author's account

Written by the statement author, for reviewers to read after their verdict. It is not a review.
Line numbers are those of the arXiv v3 source. All restatements are mine.

### What the paper prints

The footnote attached to the notation paragraph (lines 776–778) says that the paper works with
a uniform partition of `[0, T]` to simplify the notation and keep the focus on the main issues,
and that similar results hold for non-uniform time steps. Nothing else in the paper states,
proves or quantifies this. Separately, the sentence before Theorem 3.1 (lines 1638–1640, the
inventory's `sec3:efficiency-any-grid`, scoped `part-of` Theorem 3.1) says that Theorem 3.1
holds for any time grid as long as (2.1) has a solution. The Introduction's estimator (1.2) is
printed with steps `Δ_i`, i.e. on a general grid.

### The reading (`audit/READINGS.md`, row 77)

"Similar results" is read as the two a posteriori estimates of Section 3, Theorems 3.1 and
3.2, on an arbitrary partition, with constants that do not depend on the partition. This is the
most modest reading I think a reader would accept as "similar results": it does not claim
well-posedness (Theorem 2.5) or the stability estimate (Proposition 2.1) on a partition, nor
the dimension-free constants of Remark 3.1, nor the continuous-time results of Section 4. A
reviewer may hold that the footnote claims more (all of Sections 2–4); these clauses then
cover part of the claim, and the verdict should say "narrower".

- **The partition** (`Partition T N`): points `t_0, …, t_N` with `t_0 = 0`, `t_N = T`,
  strictly increasing; steps `Δ_i = t_{i+1} - t_i > 0`.
- **The objects on the partition** (`MVFBSDE/Partition.lean`) are the uniform ones with `t_i`
  in place of `i τ_N` and `Δ_i` in place of `τ_N`: grid σ-algebras `𝓕_{t_i}`; the driver's
  conditional covariance `𝔼_i[ΔW_i ΔW_i^*] = Δ_i I_d`; the scheme (2.1) with drift
  `b(t_i, Θ_i, ℙ_{Θ_i}) Δ_i` and driver `f(t_i, …) Δ_i`; the estimator (3.1) with `Δ_j` in its
  two sums; the error with `∑_i 𝔼|δZ_i|² Δ_i`. On the uniform partition each is literally the
  uniform object (`gridAdaptedL2On_uniform`, …, `estimatorOn_uniform`, `errorSqOn_uniform`).
  These are definitions the paper does not print; their honest verdict against the footnote is
  a representation of "the same objects on a non-uniform grid".
- **Constants.** Theorem 3.1 on a partition: `C > 0` after `T` and `L` only, before the
  dimensions, the space, the generator, `N`, the partition and the driver, as in Theorem 3.1.
  Theorem 3.2 on a partition: `C > 0` and `δ > 0` after the generator (as `C` and `N₀` are in
  Theorem 3.2), then every `N`, every partition with all steps `≤ δ`, every driver. In both,
  the constants come before the partition, so they cannot depend on it or on its mesh ratio.
- **The mesh condition.** Theorem 3.2's `N ≥ N₀` is read as `max_i Δ_i ≤ δ`; on the uniform
  partition `τ_N ≤ T/N₀` is the same thing (`reliable_uniform_of_nonuniform` passes from one to
  the other with `N₀ = ⌈T/δ⌉ + 1`). Theorem 3.1 has no mesh condition, as the paper says.
- **Adaptedness.** Only the forms with `Generator.IsAdapted` are stated. The uniform clauses
  "as printed" (without adaptedness) are refuted in the paper's class, and a counterexample on
  the uniform grid is one on a partition, so the non-adapted forms on partitions are false for
  the same reason; I did not add clauses for them.
- **What is quantified** follows the uniform propositions (`audit/reviews/accounts/Section3.md`):
  positive dimensions, `T > 0`, `N ≥ 1`, a probability measure, every solution `u` of (2.1) on
  the partition, inequalities in `[0, ∞]` with `ofReal C`.

### `nonuniform_error_efficient_adapted` (Theorem 3.1 on a partition)

Proved (`MVFBSDE/PartitionEfficiency.lean`, `estimatorOn_le_errorSqOn`), with the same
constant `efficiencyConstant T L` as the uniform theorem. The uniform proof carries over with
two changes: the discrete Itô isometry becomes `𝔼|∑_{j ≤ i} H_j ΔW_j|² = ∑_{j ≤ i} Δ_j 𝔼|H_j|²`,
and the Cauchy–Schwarz bound `𝔼|∑ τ V_j|² ≤ N τ² ∑ 𝔼|V_j|²` becomes the weighted bound
`𝔼|∑ Δ_j V_j|² ≤ (∑ Δ_j) ∑ Δ_j 𝔼|V_j|²` with `∑ Δ_j ≤ T`. `efficient_uniform_of_nonuniform`
derives the uniform adapted clause from it.

### `nonuniform_error_reliable_adapted` (Theorem 3.2 on a partition)

Proved (`MVFBSDE/PartitionReliability.lean`, `Reliability.errorSqOn_le_estimatorOn`), with
`C = relConst (2 C₀) T L` and `δ = τ₀`, where `τ₀` and `C₀` are the step and the constant of
Proposition 2.1 on a partition (`StabOn.exists_step_const`, `MVFBSDE/PartitionStability*.lean`):
the same functions `c1Step`/`c2Step` and `c1Const`/`c2Const` of `T, G, α, β₁, β₂, L` as in the
uniform proof, so `C` and `δ` do not depend on the partition, its mesh ratio or `N`. The
argument is the uniform one with these changes:

- the one-step identities (orthogonal decompositions, the duality step of Lemma A.2) hold with
  `Δ_i` in place of `τ_N` (`MVFBSDE/PartitionStep.lean`);
- the forward and backward Grönwall recursions run with the varying ratios `1 + κΔ_j`, and
  `∏_j (1 + κΔ_j) ≤ e^{κ ∑Δ_j} = e^{κT}`, so the forward and backward constants `K_F`, `K_B` are
  those of the uniform grid;
- Lemma A.2 is proved directly as a real inequality in the setting with finite data terms;
  every factor `Δ_i` that the uniform statement aggregates as `τ_N` (in `(4ε₂)⁻¹ + τ_N`,
  `(4ε₃)⁻¹ + τ_N ‖G‖²` and `C τ_N² ∑ …`) is bounded by `δ`, so the scalar cores `stab_case_one`,
  `stab_case_two` of the uniform proof apply with `τ := δ`;
- `∑_i a_i τ_N ≤ T max a_i` becomes `∑_i a_i Δ_i ≤ T max a_i` since `∑ Δ_i = T`;
- the auxiliary processes, their sources and the passage from Proposition 2.1 to the estimator
  are the uniform ones with `Δ_i` (`Tuple.auxiliaryOn`, `Reliability.auxSourcesOn`,
  `Reliability.estimatorOn_eq_auxEstimatorOn`, `Reliability.errorSqOn_le_of_stab`).

Only the λ₀ = 1 comparison is used, but Proposition 2.1 on a partition is proved for every
`λ₀ ∈ [0, 1]` inside the proof (it is not stated as a PaperSpec claim: the footnote is read as
claiming Theorems 3.1 and 3.2 only). The uniform proofs are left as they are; the partition
proof is a parallel one (about 3,100 lines), not a generalisation from which the uniform
theorems are derived. `reliable_uniform_of_nonuniform` shows the statement implies the uniform
adapted Theorem 3.2.

### The printed clauses

`nonuniform_error_efficient`, `nonuniform_error_reliable` (`MVFBSDE/PaperSpec/PrintedGaps.lean`)
are the adapted statements without `gen.IsAdapted 𝓕 T`. Each implies the uniform printed theorem
(`error_efficient_discrete_exp_of_nonuniform`, `error_reliable_discrete_exp_of_nonuniform`), so
the refutations of Theorems 3.1 and 3.2 as printed refute them
(`nonuniform_error_efficient_admissible`, `nonuniform_error_reliable_admissible`,
`MVFBSDEContinuous/Acceptance/PrintedGaps.lean`). Their witnesses are the adapted ones without
the adaptedness conjunct. Not reviewed.

### Witnesses

`nonuniform_error_efficient_adapted_hypotheses`, `nonuniform_error_reliable_adapted_hypotheses`:
the coin space with `T = 1`, the linear generator (satisfying (H.1) with `G = I_1`,
`α = β₁ = β₂ = L = 1`, and adapted), the initial value `coinInit`; for every `N ≥ 2` the
partition `t_k = (k/N)²` (`sqPartition N`), whose first two steps `1/N²` and `3/N²` differ and
whose steps are all at most `2/N` (so it meets every mesh bound `δ` for large `N`); the coin
walk `W_k = ∑_{j<k} √Δ_j ε_j` as driver; `û = (W, W, I_1, 0)` in the solution space; and the
solution `X_i = Y_i = ∏_{j<i}(1 - Δ_j) ξ₀`, `Z = M = 0` of (2.1) on the partition.
