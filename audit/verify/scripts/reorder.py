"""Derive the per-dimension and per-setting readings of Lemma A.3 from the printed defs.

Only two textual moves are made: the quantifier over `d` joins `n m` (the order of (H.1)), and,
for the setting reading, the space with its Brownian setting moves before `∀ ε₁ ε₂ ... ∃ C`.
"""
import re, sys

ROOT = "/home/user/mvfbsde-aposteriori-lean/MVFBSDEContinuous/PaperSpec/"

def body(path, name):
    src = open(ROOT + path, encoding="utf-8").read()
    m = re.search(r"^def " + re.escape(name) + r" : Prop :=\n(.*?)\n\n", src, re.S | re.M)
    return m.group(1)

def rep1(s, old, new):
    assert s.count(old) == 1, (old, s.count(old))
    return s.replace(old, new)

HEAD_OLD = "  ∀ (n m : ℕ), 0 < n → 0 < m → ∀ T : ℝ, 0 < T →\n"
HEAD_NEW = "  ∀ (n m d : ℕ), 0 < n → 0 < m → 0 < d → ∀ T : ℝ, 0 < T →\n"
D_LINE = "  ∀ (d : ℕ), 0 < d →\n"
SPACE_OLD = ("  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]\n"
             "    (S : BrownianSetting P d) (ξ₀ : Ω → Vec n) (gen : Generator Ω n m d),\n")
SPACE_NEW = "  ∀ (ξ₀ : Ω → Vec n) (gen : Generator Ω n m d),\n"
EPS = "  ∀ ε₁ ε₂ : ℝ, 0 < ε₁ → 0 < ε₂ → ∃ C : ℝ, 0 < C ∧\n"
SPACE_BEFORE = ("  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]\n"
                "    (S : BrownianSetting P d),\n")

def dim(b):
    b = rep1(b, HEAD_OLD, HEAD_NEW)
    return rep1(b, D_LINE, "")

def setting(b):
    b = dim(b)
    b = rep1(b, SPACE_OLD, SPACE_NEW)
    return rep1(b, EPS, SPACE_BEFORE + EPS)

out = {}
for path, name in [("AppendixA3.lean", "a_prior_time_error"),
                   ("AppendixA3Literal.lean", "a_prior_time_error_literal")]:
    b = body(path, name)
    out[name + "_dim"] = dim(b)
    out[name + "_setting"] = setting(b)
for k, v in out.items():
    print("=== " + k)
    print(v)
