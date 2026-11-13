# Notes from the reading pass

Working notes of the readers who inventoried the paper, kept because the Lean statements and
proofs are planned from them. They are the readers' interpretations, in their own words, with
line numbers of the arXiv v3 source. They are not part of the audit: `audit/claims.json` is the
inventory, `audit/FINDINGS.md` the findings, `audit/READINGS.md` the readings the definitions
embody.

- `intro.md`, `sec2.md`, `sec3.md`, `sec4.md`, `appA2.md`: per part of the paper, the entries
  found, what a formalisation must define and every choice the text leaves open, which results
  use which, and the risks. (The digest of the first appendix part, with the proofs of
  Proposition 2.1 and Lemma 2.3, was lost; `audit/claims.json` lists its 54 proof steps.)
- `versions.md`: the journal version against arXiv v3, statement by statement.
- `verification-section4.md`: the second reading of the findings on Theorem 4.2 and on the
  proof of Proposition 4.1.
- `filtration.md`: the usual augmentation of the Brownian filtration equals the completion of the
  raw filtration, in Lean, and what that settles.
- `substrate.md`: what Mathlib and LevyStochCalc provide for this paper, and what is missing.
