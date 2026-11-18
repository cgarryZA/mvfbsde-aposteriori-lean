"""Derive the setting-first readings of Theorem 3.1 from the printed defs of Section 3.

Writes `MVFBSDE/PaperSpec/Section3Setting.lean`. The conclusion and the hypotheses are copied
from `error_efficient_discrete_exp` (grid solution space) and from the efficiency half of
`estimator_equivalent_to_error_literal` (solution space on `[0, T]`); only the binders move:

* the dimensions, `T`, the probability space and the filtration come first (the Notation of
  Section 2), then the driver: a family `N ↦ W^N` (grid drivers, or drivers on `[0, T]`), or one
  driver on `[0, T]` for every grid (`_single`), as in the `_literal` / `_single` clauses of
  Theorem 3.2;
* then `L` and `∃ C`, then the initial value and the generator with (H.1)(2) (the dependence
  order: `C` depends only on `T` and `L`), or the initial value and the generator with (H.1)(2)
  and then `∃ C` (`_fixed`, the order of the sentence, which assumes (H.1)(2) first);
* then `N`, the approximation and the solution.

The same moves are made on `nonuniform_error_efficient` (the footnote's Theorem 3.1 on
partitions), whose driver is a family `(N, π) ↦ W^{N, π}` of driving martingales on the
partitions, given with the setting.

Run: python3 -I audit/verify/scripts/reorder_section3_setting.py
"""
import re

ROOT = "/home/user/mvfbsde-aposteriori-lean/"
SRC = ROOT + "MVFBSDE/PaperSpec/Section3.lean"
SRC_NU = ROOT + "MVFBSDE/PaperSpec/PrintedGaps.lean"
OUT = ROOT + "MVFBSDE/PaperSpec/Section3Setting.lean"


def body(src, name):
    m = re.search(r"^def " + re.escape(name) + r" : Prop :=\n(.*?)\n\n", src, re.S | re.M)
    return m.group(1).split("\n")


def take(lines, line):
    assert lines.count(line) == 1, line
    return line


src = open(SRC, encoding="utf-8").read()
grid = body(src, "error_efficient_discrete_exp")
lit = body(src, "estimator_equivalent_to_error_literal")

# The pieces of the printed grid statement, checked to be present verbatim.
G_HEAD = take(grid, "  ∀ T : ℝ, 0 < T → ∀ L : ℝ, ∃ C : ℝ, 0 < C ∧")
G_DIMS = take(grid, "    ∀ (n m d : ℕ), 0 < n → 0 < m → 0 < d →")
G_SPACE = take(grid, "    ∀ (Ω : Type) [m0 : MeasurableSpace Ω] (P : Measure Ω) "
                     "[IsProbabilityMeasure P]")
G_GEN = take(grid, "      (𝓕 : Filtration ℝ m0) (ξ₀ : Ω → Vec n) (gen : Generator Ω n m d),")
G_HYP = take(grid, "      gen.IsMeasurable (m0 := m0) T → LipschitzH1 P T gen L →")
G_N = take(grid, "      ∀ N : ℕ, 1 ≤ N → ∀ W : Fin (N + 1) → Ω → Vec d, "
                 "IsDrivingMartingale P 𝓕 T N W →")
G_REST = grid[grid.index(G_N) + 1:]
assert len(grid) == 9 and len(G_REST) == 3

# The literal solution space and the efficiency half of the literal equivalence.
L_W = take(lit, "      ∀ W : ℕ → ℝ → Ω → Vec d, "
                "(∀ N : ℕ, 1 ≤ N → Bridges.IsContinuousDriver P 𝓕 T N (W N)) →")
L_C = take(lit, "      ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, 1 ≤ N → N₀ ≤ N →")
i0 = lit.index(L_C) + 1
L_CONJ = take(lit, "          errorSq P T N (Bridges.literalTuple T N Xa Ya Za Ma) "
                   "(Bridges.literalTuple T N X Y Z M) ∧")
L_SPACE = lit[i0:lit.index(L_CONJ) - 2]
L_EFF = lit[lit.index(L_CONJ) - 2:lit.index(L_CONJ) + 1]
L_EFF[-1] = L_EFF[-1][:-2]  # drop the conjunction with the reliability half

HEAD = "  ∀ (n m d : ℕ), 0 < n → 0 < m → 0 < d → ∀ T : ℝ, 0 < T →"
SPACE = [G_SPACE, "      (𝓕 : Filtration ℝ m0),"]
LC = "      ∀ L : ℝ, ∃ C : ℝ, 0 < C ∧"
GEN = ["      ∀ (ξ₀ : Ω → Vec n) (gen : Generator Ω n m d),", G_HYP]
GEN_FIXED = ["      ∀ L : ℝ, ∀ (ξ₀ : Ω → Vec n) (gen : Generator Ω n m d),", G_HYP,
             "      ∃ C : ℝ, 0 < C ∧"]
N_ONLY = "      ∀ N : ℕ, 1 ≤ N →"

# Grid solution space, grid driver family `W : (N : ℕ) → Fin (N + 1) → Ω → Vec d`.
GRID_W = ["      ∀ W : (N : ℕ) → Fin (N + 1) → Ω → Vec d,",
          "        (∀ N : ℕ, 1 ≤ N → IsDrivingMartingale P 𝓕 T N (W N)) →"]
GRID_REST = [re.sub(r"\bW\b", "(W N)", l) for l in G_REST]


def literal_space(single):
    if single:
        return [l.replace("(W N)", "W") for l in L_SPACE], \
               [l.replace("(W N)", "W") for l in L_EFF]
    return L_SPACE, L_EFF


SINGLE_W = ["      ∀ W : ℝ → Ω → Vec d, "
            "(∀ N : ℕ, 1 ≤ N → Bridges.IsContinuousDriver P 𝓕 T N W) →"]

# The footnote's statement on partitions.
nu = body(open(SRC_NU, encoding="utf-8").read(), "nonuniform_error_efficient")
assert nu[:4] == [G_HEAD, G_DIMS, G_SPACE, G_GEN] and nu[4] == G_HYP
NU_N = take(nu, "      ∀ N : ℕ, 1 ≤ N → ∀ π : Partition T N,")
NU_W = take(nu, "      ∀ W : Fin (N + 1) → Ω → Vec d, IsDrivingMartingaleOn P 𝓕 π W →")
NU_REST = nu[nu.index(NU_W) + 1:]
assert len(nu) == 10 and len(NU_REST) == 3
NU_FAM = ["      ∀ W : (N : ℕ) → Partition T N → Fin (N + 1) → Ω → Vec d,",
          "        (∀ N : ℕ, 1 ≤ N → ∀ π : Partition T N, IsDrivingMartingaleOn P 𝓕 π (W N π)) →"]
NU_REST2 = [re.sub(r"\bW\b", "(W N π)", l) for l in NU_REST]

out = {}
for fixed in (False, True):
    sfx = "_fixed" if fixed else ""
    gen = GEN_FIXED if fixed else [LC] + GEN
    out["error_efficient_discrete_exp_setting" + sfx] = \
        [HEAD] + SPACE + GRID_W + gen + [N_ONLY] + GRID_REST
    sp, eff = literal_space(False)
    out["error_efficient_discrete_exp_setting_literal" + sfx] = \
        [HEAD] + SPACE + [L_W] + gen + [N_ONLY] + sp + eff
    sp, eff = literal_space(True)
    out["error_efficient_discrete_exp_setting_single" + sfx] = \
        [HEAD] + SPACE + SINGLE_W + gen + [N_ONLY] + sp + eff
    out["nonuniform_error_efficient_setting" + sfx] = \
        [HEAD] + SPACE + NU_FAM + gen + [NU_N] + NU_REST2

DOC = {
"error_efficient_discrete_exp_setting":
"""/-- Theorem 3.1 (efficiency of the estimator) as printed, with the setting fixed first: the
statement of `error_efficient_discrete_exp` with the dimensions, `T`, the probability space, the
filtration and a family `N ↦ W^N` of grid driving martingales given before `L` and `C`, and the
initial value, the generator, `N`, `û` and the solution after `C`. -/""",
"error_efficient_discrete_exp_setting_literal":
"""/-- Theorem 3.1 as printed, read literally, with the setting fixed first: the statement of
`error_efficient_discrete_exp_setting` for the solution space of Definition 2.1 on `[0, T]` and a
family `N ↦ W^N` of driving martingales on `[0, T]`. -/""",
"error_efficient_discrete_exp_setting_single":
"""/-- Theorem 3.1 as printed, read literally with one driver, with the setting fixed first: the
statement of `error_efficient_discrete_exp_setting_literal` for a single driving martingale `W`
on `[0, T]` that serves every grid `π_N`. -/""",
"error_efficient_discrete_exp_setting_fixed":
"""/-- Theorem 3.1 as printed, with the setting, the initial value and the generator fixed first:
the statement of `error_efficient_discrete_exp_setting` with the initial value and the generator
satisfying (H.1)(2) given before `C`, as the sentence assumes (H.1)(2) before the constant. -/""",
"error_efficient_discrete_exp_setting_literal_fixed":
"""/-- Theorem 3.1 as printed, read literally, with the setting, the initial value and the
generator fixed first: the statement of `error_efficient_discrete_exp_setting_literal` with the
initial value and the generator satisfying (H.1)(2) given before `C`. -/""",
"error_efficient_discrete_exp_setting_single_fixed":
"""/-- Theorem 3.1 as printed, read literally with one driver, with the setting, the initial value
and the generator fixed first: the statement of `error_efficient_discrete_exp_setting_single`
with the initial value and the generator satisfying (H.1)(2) given before `C`. -/""",
"nonuniform_error_efficient_setting":
"""/-- Theorem 3.1 on a non-uniform partition (the footnote to Theorem 3.1), as printed, with the
setting fixed first: the statement of `nonuniform_error_efficient` with the dimensions, `T`, the
probability space, the filtration and a family `(N, π) ↦ W^{N, π}` of driving martingales on the
partitions given before `L` and `C`, and the initial value, the generator, `N`, `π`, `û` and the
solution after `C`. -/""",
"nonuniform_error_efficient_setting_fixed":
"""/-- Theorem 3.1 on a non-uniform partition, as printed, with the setting, the initial value and
the generator fixed first: the statement of `nonuniform_error_efficient_setting` with the initial
value and the generator satisfying (H.1)(2) given before `C`. -/""",
}

HEADER = """/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDE.PaperSpec.Section3
import MVFBSDE.PaperSpec.PrintedGaps

/-!
# Theorem 3.1 with the setting fixed before the constant

Theorem 3.1 of the paper (arXiv v3; the same number in the journal version) as printed, without
adaptedness, with the probability space, its filtration and the driving martingale fixed before
the constant `C`, as the Notation of Section 2 fixes them before every statement. The statements
are those of `error_efficient_discrete_exp` with the binders moved: the dimensions, `T`, the space
and the filtration, then the driver (a family `N ↦ W^N` of grid drivers; read literally, a family
of drivers on `[0, T]` with the solution space of Definition 2.1 on `[0, T]` (`_literal`), or one
driver on `[0, T]` for every grid (`_single`)), then `L` and `C`, then the initial value and the
generator with (H.1)(2), `N`, the approximation and the solution. The `_fixed` forms give the
initial value and the generator before `C`. The `nonuniform_` forms are those of the footnote's
statement on partitions, `nonuniform_error_efficient`, with a family of drivers on the partitions.
-/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace MVFBSDE.PaperSpec

"""

ORDER = ["error_efficient_discrete_exp_setting", "error_efficient_discrete_exp_setting_literal",
         "error_efficient_discrete_exp_setting_single",
         "error_efficient_discrete_exp_setting_fixed",
         "error_efficient_discrete_exp_setting_literal_fixed",
         "error_efficient_discrete_exp_setting_single_fixed",
         "nonuniform_error_efficient_setting", "nonuniform_error_efficient_setting_fixed"]
parts = [HEADER]
for k in ORDER:
    parts.append(DOC[k] + "\ndef " + k + " : Prop :=\n" + "\n".join(out[k]) + "\n\n")
parts.append("end MVFBSDE.PaperSpec\n")
txt = "".join(parts)
assert max(len(l) for l in txt.splitlines()) <= 100, \
    [l for l in txt.splitlines() if len(l) > 100]
open(OUT, "w", encoding="utf-8").write(txt)
print(txt)
