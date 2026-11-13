/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDE.PaperSpec.NonUniform
import MVFBSDE.PaperSpec.Section3
import MVFBSDE.PartitionEfficiency
import MVFBSDE.PartitionReliability
import MVFBSDE.Examples.PartitionCoin

/-!
# Proofs of the statements of the footnote on non-uniform time steps

Each theorem named after a proposition of `MVFBSDE.PaperSpec` has it as its type; a theorem named
`<name>_hypotheses` is a witness that the hypotheses of `PaperSpec.<name>` hold together.

The witnesses are on the coin space with `T = 1`, the linear generator (`G = I_1`,
`α = β₁ = β₂ = L = 1`) and the initial value `coinInit`, on the partition `t_k = (k/N)²`
(`sqPartition N`), which is not uniform for `N ≥ 2` and has all steps at most `2 / N`; the driver
is the coin walk of the partition, the approximation `(W, W, I_1, 0)` and the solution `linSolOn`.
Where a statement asks for partitions with steps at most `δ`, the witness gives one for every
`N ≥ 2`, so for every `δ > 0` the statement may choose.

The theorems `*_uniform_of_nonuniform` show that each statement on partitions implies the
corresponding uniform statement of Section 3, through the uniform partition.
-/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace MVFBSDE.Acceptance

theorem nonuniform_error_efficient_adapted : PaperSpec.nonuniform_error_efficient_adapted := by
  intro T hT L
  refine ⟨efficiencyConstant T L, efficiencyConstant_pos T L, ?_⟩
  intro n m d _ _ _ Ω m0 P _ 𝓕 ξ₀ gen _ hadapt hlip N _ π W hW û hû u hu
  refine ENNReal.div_le_of_le_mul ?_
  rw [mul_comm]
  exact estimatorOn_le_errorSqOn hadapt hlip π hW hû hu

theorem nonuniform_error_reliable_adapted : PaperSpec.nonuniform_error_reliable_adapted := by
  intro n m d _ _ _ T hT Ω m0 P _ 𝓕 ξ₀ gen G α β₁ β₂ L hH had
  exact Reliability.errorSqOn_le_estimatorOn hT hH had

/-- The statement of Theorem 3.1 on partitions implies Theorem 3.1 with adapted coefficients on
the uniform grid. -/
theorem efficient_uniform_of_nonuniform (h : PaperSpec.nonuniform_error_efficient_adapted) :
    PaperSpec.error_efficient_discrete_exp_adapted := by
  intro T hT L
  obtain ⟨C, hC, hall⟩ := h T hT L
  refine ⟨C, hC, ?_⟩
  intro n m d hn hm hd Ω m0 P _ 𝓕 ξ₀ gen hmeas hadapt hlip N hN W hW û hû u hu
  have := hall n m d hn hm hd Ω P 𝓕 ξ₀ gen hmeas hadapt hlip N hN (Partition.uniform hT hN) W
    ((isDrivingMartingaleOn_uniform hT hN W).2 hW) û ((inSNOn_uniform hT hN W û).2 hû) u
    ((isSolutionOn_uniform hT hN ξ₀ gen W u).2 hu)
  rwa [estimatorOn_uniform, errorSqOn_uniform] at this

/-- The statement of Theorem 3.2 on partitions implies Theorem 3.2 with adapted coefficients on
the uniform grid: `N₀ = ⌈T/δ⌉ + 1` gives `τ_N ≤ δ`. -/
theorem reliable_uniform_of_nonuniform (h : PaperSpec.nonuniform_error_reliable_adapted) :
    PaperSpec.error_reliable_discrete_exp_adapted := by
  intro n m d hn hm hd T hT Ω m0 P _ 𝓕 ξ₀ gen G α β₁ β₂ L hH had
  obtain ⟨C, hC, δ, hδ, hall⟩ := h n m d hn hm hd T hT Ω P 𝓕 ξ₀ gen G α β₁ β₂ L hH had
  refine ⟨C, hC, ⌈T / δ⌉₊ + 1, fun N hN hNN W hW û hû u hu => ?_⟩
  have hstep : ∀ i : Fin N, (Partition.uniform hT hN).step i ≤ δ := fun i => by
    rw [Partition.uniform_step]
    have h1 : T / δ ≤ ⌈T / δ⌉₊ := Nat.le_ceil _
    have h2 : (⌈T / δ⌉₊ : ℝ) + 1 ≤ N := by exact_mod_cast hNN
    have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
    unfold stepSize
    rw [div_le_iff₀ hN0]
    have := (div_le_iff₀ hδ).1 (show T / δ ≤ N by linarith)
    linarith
  have := hall N hN (Partition.uniform hT hN) hstep W
    ((isDrivingMartingaleOn_uniform hT hN W).2 hW) û ((inSNOn_uniform hT hN W û).2 hû) u
    ((isSolutionOn_uniform hT hN ξ₀ gen W u).2 hu)
  rwa [estimatorOn_uniform, errorSqOn_uniform] at this

/-- The hypotheses of `nonuniform_error_efficient_adapted` hold together on the coin space with
`T = 1` and the linear generator: for every `N ≥ 2`, on the partition `sqPartition N`, whose
first two steps differ, the coin walk is a driving martingale, `walkTupleOn` lies in the
solution space and `linSolOn` solves (2.1). -/
theorem nonuniform_error_efficient_adapted_hypotheses :
    IsProbabilityMeasure coinMeasure ∧
      (linearGenerator CoinSpace 1).IsMeasurable (m0 := MeasurableSpace.pi) 1 ∧
      (linearGenerator CoinSpace 1).IsAdapted coinFiltration 1 ∧
      LipschitzH1 coinMeasure 1 (linearGenerator CoinSpace 1) 1 ∧
      ∀ N : ℕ, ∀ hN : 2 ≤ N,
        (sqPartition N (by omega)).step ⟨0, by omega⟩
          ≠ (sqPartition N (by omega)).step ⟨1, by omega⟩ ∧
        IsDrivingMartingaleOn coinMeasure coinFiltration (sqPartition N (by omega))
          (coinWalkOn (sqPartition N (by omega))) ∧
        InSNOn coinMeasure coinFiltration (sqPartition N (by omega))
          (coinWalkOn (sqPartition N (by omega))) (walkTupleOn (sqPartition N (by omega))) ∧
        IsSolutionOn coinMeasure coinFiltration (sqPartition N (by omega)) coinInit
          (linearGenerator CoinSpace 1) (coinWalkOn (sqPartition N (by omega)))
          (linSolOn (sqPartition N (by omega)) coinInit) :=
  ⟨inferInstance, coin_assumptionH1.measurable, linearGenerator_isAdapted coinFiltration 1,
    coin_assumptionH1.lipschitz, fun _ hN =>
    ⟨sqPartition_step_ne hN, isDrivingMartingaleOn_coinWalkOn _, walkTupleOn_inSNOn _,
      linSolOn_inSNOn _ _ _ _ memL2At_coinInit, linSolOn_solvesSchemeOn _ _ _ _⟩⟩

/-- The hypotheses of `nonuniform_error_reliable_adapted` hold together on the coin space with
`T = 1`: the linear generator satisfies (H.1) with `coinInit`, `G = I_1`, `α = β₁ = β₂ = L = 1`
and is adapted, and for every `N ≥ 2` the partition `sqPartition N` has all steps at most
`2 / N` and two different steps, the coin walk is a driving martingale on it, `walkTupleOn` lies
in its solution space and `linSolOn` solves (2.1) on it. -/
theorem nonuniform_error_reliable_adapted_hypotheses :
    IsProbabilityMeasure coinMeasure ∧
      AssumptionH1 coinMeasure coinFiltration 1 coinInit (linearGenerator CoinSpace 1)
        1 1 1 1 1 ∧
      (linearGenerator CoinSpace 1).IsAdapted coinFiltration 1 ∧
      ∀ N : ℕ, ∀ hN : 2 ≤ N,
        (∀ i : Fin N, (sqPartition N (by omega)).step i ≤ 2 / N) ∧
        (sqPartition N (by omega)).step ⟨0, by omega⟩
          ≠ (sqPartition N (by omega)).step ⟨1, by omega⟩ ∧
        IsDrivingMartingaleOn coinMeasure coinFiltration (sqPartition N (by omega))
          (coinWalkOn (sqPartition N (by omega))) ∧
        InSNOn coinMeasure coinFiltration (sqPartition N (by omega))
          (coinWalkOn (sqPartition N (by omega))) (walkTupleOn (sqPartition N (by omega))) ∧
        IsSolutionOn coinMeasure coinFiltration (sqPartition N (by omega)) coinInit
          (linearGenerator CoinSpace 1) (coinWalkOn (sqPartition N (by omega)))
          (linSolOn (sqPartition N (by omega)) coinInit) :=
  ⟨inferInstance, coin_assumptionH1, linearGenerator_isAdapted coinFiltration 1, fun _ hN =>
    ⟨sqPartition_step_le _, sqPartition_step_ne hN, isDrivingMartingaleOn_coinWalkOn _,
      walkTupleOn_inSNOn _, linSolOn_inSNOn _ _ _ _ memL2At_coinInit,
      linSolOn_solvesSchemeOn _ _ _ _⟩⟩

end MVFBSDE.Acceptance
