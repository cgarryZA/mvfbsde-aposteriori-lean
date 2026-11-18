/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDEContinuous.Acceptance.LemmaA3Literal
import MVFBSDEContinuous.PaperSpec.AppendixA3Dim

/-!
# Lemma A.3 with the constant fixed after the dimension

The counterexamples to Lemma A.3 of `LemmaA3Printed` and `LemmaA3Literal` live in dimension
`n = m = d = 1` on one completed Wiener space, both chosen before the constant `C`; only the
level of the generator depends on `C`. They therefore refute the readings of
`PaperSpec.AppendixA3Dim`, in which `C` may depend on `d` and on the Brownian setting. Each
reading follows from the one before it, so these refutations imply those of the uniform
statements.
-/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace MVFBSDE.Acceptance

open Bridges

/-! ### The grid solution space -/

/-- Lemma A.3 with a constant uniform in `d` implies the reading with a constant for each `d`. -/
theorem a_prior_time_error_dim_of_uniform :
    PaperSpec.a_prior_time_error → PaperSpec.a_prior_time_error_dim := by
  intro h n m d hn hm hd T hT G α β₁ β₂ L ε₁ ε₂ h₁ h₂
  obtain ⟨C, hC, hall⟩ := h n m hn hm T hT G α β₁ β₂ L ε₁ ε₂ h₁ h₂
  exact ⟨C, hC, hall d hd⟩

/-- Lemma A.3 with a constant for each `d` implies the reading with a constant for each `d` and
each Brownian setting. -/
theorem a_prior_time_error_setting_of_dim :
    PaperSpec.a_prior_time_error_dim → PaperSpec.a_prior_time_error_setting := by
  intro h n m d hn hm hd T hT G α β₁ β₂ L Ω _ P _ S ε₁ ε₂ h₁ h₂
  obtain ⟨C, hC, hall⟩ := h n m d hn hm hd T hT G α β₁ β₂ L ε₁ ε₂ h₁ h₂
  exact ⟨C, hC, fun ξ₀ gen => hall Ω P S ξ₀ gen⟩

/-- Lemma A.3 with a constant for each `d` and each Brownian setting fails at `d = 1` on the
completed Wiener space, with the generators `a3Gen S K` of `a_prior_time_error_admissible`. -/
theorem a_prior_time_error_setting_admissible : ¬ PaperSpec.a_prior_time_error_setting := by
  intro h
  obtain ⟨Ω, _, P, _, S, -⟩ := exists_complete_setting
  have hg1 : gaussAbs ≤ 1 := gaussAbs_le_one S
  have hgtop : gaussAbs ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top hg1
  have hg_eq : gaussAbs = ENNReal.ofReal gaussAbs.toReal := (ENNReal.ofReal_toReal hgtop).symm
  have hg : 0 < gaussAbs.toReal := ENNReal.toReal_pos gaussAbs_pos.ne' hgtop
  obtain ⟨C, hC, hall⟩ := h 1 1 1 one_pos one_pos one_pos 1 one_pos 1 1 0 (3 / 4) 2 Ω P S
    (gaussAbs.toReal ^ 2 / 704) (gaussAbs.toReal ^ 2 / 32) (by positivity) (by positivity)
  obtain ⟨K', hK1, hK2⟩ := exists_a3_level hg C
    (36 * (gaussAbs.toReal ^ 2 / 704) + 2 * (gaussAbs.toReal ^ 2 / 32))
  have key := hall (fun _ => a3X0) (a3Gen S (K' + 1))
    (a3Gen_assumptionH1 S (K' + 1)) (a3Modulus (K' + 1)) (a3Gen_timeRegularity S (K' + 1))
    (64 ^ (K' + 1)) (Nat.one_le_pow _ _ (by norm_num)) _ _ _ (a3Gen_solves S (K' + 1))
    (a3Tuple S (K' + 1)) (a3Tuple_isSolution S (by omega))
  exact a3_bound_fails S K' hC hg hg_eq hK1 hK2 key

/-- Lemma A.3 with a constant for each `d` fails. -/
theorem a_prior_time_error_dim_admissible : ¬ PaperSpec.a_prior_time_error_dim :=
  fun h => a_prior_time_error_setting_admissible (a_prior_time_error_setting_of_dim h)

/-- Lemma A.3 with a constant uniform in `d` fails, as a consequence of
`a_prior_time_error_dim_admissible`. -/
theorem a_prior_time_error_admissible_of_dim : ¬ PaperSpec.a_prior_time_error :=
  fun h => a_prior_time_error_dim_admissible (a_prior_time_error_dim_of_uniform h)

/-! ### The solution space read literally -/

/-- Lemma A.3 read literally with a constant uniform in `d` implies the reading with a constant
for each `d`. -/
theorem a_prior_time_error_literal_dim_of_uniform :
    PaperSpec.a_prior_time_error_literal → PaperSpec.a_prior_time_error_literal_dim := by
  intro h n m d hn hm hd T hT G α β₁ β₂ L ε₁ ε₂ h₁ h₂
  obtain ⟨C, hC, hall⟩ := h n m hn hm T hT G α β₁ β₂ L ε₁ ε₂ h₁ h₂
  exact ⟨C, hC, hall d hd⟩

/-- Lemma A.3 read literally with a constant for each `d` implies the reading with a constant for
each `d` and each Brownian setting. -/
theorem a_prior_time_error_literal_setting_of_dim :
    PaperSpec.a_prior_time_error_literal_dim →
      PaperSpec.a_prior_time_error_literal_setting := by
  intro h n m d hn hm hd T hT G α β₁ β₂ L Ω _ P _ S ε₁ ε₂ h₁ h₂
  obtain ⟨C, hC, hall⟩ := h n m d hn hm hd T hT G α β₁ β₂ L ε₁ ε₂ h₁ h₂
  exact ⟨C, hC, fun ξ₀ gen => hall Ω P S ξ₀ gen⟩

/-- Lemma A.3 read literally, with a constant for each `d` and each Brownian setting, fails at
`d = 1` on the completed Wiener space, with the generators `meanClipGen S K` of
`a_prior_time_error_literal_admissible`. -/
theorem a_prior_time_error_literal_setting_admissible :
    ¬ PaperSpec.a_prior_time_error_literal_setting := by
  intro h
  obtain ⟨Ω, _, P, _, S, -⟩ := exists_complete_setting
  have hg1 : gaussAbs ≤ 1 := gaussAbs_le_one S
  have hgtop : gaussAbs ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top hg1
  have hg_eq : gaussAbs = ENNReal.ofReal gaussAbs.toReal := (ENNReal.ofReal_toReal hgtop).symm
  have hg : 0 < gaussAbs.toReal := ENNReal.toReal_pos gaussAbs_pos.ne' hgtop
  have hg1' : gaussAbs.toReal ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one
    (by rw [ENNReal.ofReal_one]; exact hg1)
  obtain ⟨C, hC, hall⟩ := h 1 1 1 one_pos one_pos one_pos 1 one_pos 1 0 (1 / 2) 0 1 Ω P S
    (1 / 8) (gaussAbs.toReal ^ 2 / 320) (by norm_num) (by positivity)
  obtain ⟨K', hK⟩ := exists_mc_level hg C
  have hN1 : 1 ≤ 64 ^ (K' + 1) := Nat.one_le_pow _ _ (by norm_num)
  have hμ2 : 2 ≤ a3mu S (K' + 1) := by
    have h1 := a3mu_ge S K' hg_eq
    have h2 : (2 ^ K' / 2 * gaussAbs.toReal) ^ 2 = gaussAbs.toReal ^ 2 * (2 ^ K') ^ 2 / 4 := by
      ring
    have h3 : 0 ≤ 2 ^ K' / 2 * gaussAbs.toReal := by positivity
    nlinarith [pow_le_pow_left₀ h3 h1 2]
  obtain ⟨hlit, e⟩ := LiteralInSN.of_inSN_of_M_eq_zero one_pos hN1
    (mcTuple_inSN S (K' + 1)) rfl S.W
  have key := hall 0 (meanClipGen S (K' + 1))
    (meanClipGen_assumptionH1 S (K' + 1) _ 1) levelModulus
    (meanClipGen_timeRegularity S (K' + 1) 1) (64 ^ (K' + 1)) hN1 _ _ _
    (meanClipGen_solves S (K' + 1) 1) _ _ _ _ hlit
    (by rw [e]; exact mcTuple_solvesScheme S (by omega) hμ2)
  rw [e] at key
  exact mc_bound_fails S K' hC hg hg1' hg_eq hK key

/-- Lemma A.3 read literally, with a constant for each `d`, fails. -/
theorem a_prior_time_error_literal_dim_admissible :
    ¬ PaperSpec.a_prior_time_error_literal_dim :=
  fun h => a_prior_time_error_literal_setting_admissible
    (a_prior_time_error_literal_setting_of_dim h)

/-- Lemma A.3 read literally, with a constant uniform in `d`, fails, as a consequence of
`a_prior_time_error_literal_dim_admissible`. -/
theorem a_prior_time_error_literal_admissible_of_dim :
    ¬ PaperSpec.a_prior_time_error_literal :=
  fun h => a_prior_time_error_literal_dim_admissible
    (a_prior_time_error_literal_dim_of_uniform h)

end MVFBSDE.Acceptance
