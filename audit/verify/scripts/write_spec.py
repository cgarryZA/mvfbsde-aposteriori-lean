import importlib.util, io, contextlib
spec = importlib.util.spec_from_file_location("reorder",
    "/tmp/claude-0/-home-user/fb91e668-196b-5835-b602-aa4120292562/scratchpad/gen/reorder.py")
mod = importlib.util.module_from_spec(spec)
with contextlib.redirect_stdout(io.StringIO()):
    spec.loader.exec_module(mod)
B = mod.out
DOC = {
"a_prior_time_error_dim":
"""/-- Lemma A.3 as printed, with the constant allowed to depend on the dimension `d`: the
statement of `a_prior_time_error` with the quantifier over `d` placed, as in (H.1), with `n` and
`m` before the constant `C`. -/""",
"a_prior_time_error_setting":
"""/-- Lemma A.3 as printed, with the constant allowed to depend on the dimension `d` and on the
Brownian setting: the statement of `a_prior_time_error_dim` with the probability space, its
filtration and its Brownian motion fixed before the constant `C`. -/""",
"a_prior_time_error_literal_dim":
"""/-- Lemma A.3 as printed, read literally, with the constant allowed to depend on the dimension
`d`: the statement of `a_prior_time_error_literal` with the quantifier over `d` placed, as in
(H.1), with `n` and `m` before the constant `C`. -/""",
"a_prior_time_error_literal_setting":
"""/-- Lemma A.3 as printed, read literally, with the constant allowed to depend on the dimension
`d` and on the Brownian setting: the statement of `a_prior_time_error_literal_dim` with the
probability space, its filtration and its Brownian motion fixed before the constant `C`. -/""",
}
HEADER = """/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDEContinuous.PaperSpec.AppendixA3Literal

/-!
# Lemma A.3 with the constant fixed after the dimension

Lemma A.3 of the paper (arXiv v3; the same number in the journal version) under (H.1), which
fixes the dimensions `n`, `m`, `d` before the constants of the lemma. The statements here are
those of `a_prior_time_error` and `a_prior_time_error_literal` with the quantifier over `d`
moved before the constant `C`, and, in the `_setting` forms, also the probability space with its
filtration and Brownian motion, which the paper fixes before (H.1). The generator, the initial
value, the modulus of (H.2), the grid and the solutions stay after `C`, which the paper lets
depend only on `ε₁`, `ε₂` and the constants of (H.1).
-/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace MVFBSDE.PaperSpec

"""
parts = [HEADER]
for k in ["a_prior_time_error_dim", "a_prior_time_error_setting",
          "a_prior_time_error_literal_dim", "a_prior_time_error_literal_setting"]:
    parts.append(DOC[k] + "\ndef " + k + " : Prop :=\n" + B[k] + "\n\n")
parts.append("end MVFBSDE.PaperSpec\n")
txt = "".join(parts)
assert max(len(l) for l in txt.splitlines()) <= 100
open("/home/user/mvfbsde-aposteriori-lean/MVFBSDEContinuous/PaperSpec/AppendixA3Dim.lean",
     "w", encoding="utf-8").write(txt)
