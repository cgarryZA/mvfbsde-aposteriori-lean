# A posteriori error estimates for fully coupled McKean–Vlasov FBSDEs, in Lean

A Lean 4 + Mathlib formalisation, in progress, of

> C. Reisinger, W. Stockinger and Y. Zhang, *A posteriori error estimates for fully coupled
> McKean–Vlasov forward-backward SDEs*, IMA Journal of Numerical Analysis 44 (2024), 2323–2369,
> [doi:10.1093/imanum/drad060](https://doi.org/10.1093/imanum/drad060),
> [arXiv:2007.07731](https://arxiv.org/abs/2007.07731).

**Status: nothing is formalised yet.** The library `MVFBSDE` declares nothing.
[MachineChecked](https://github.com/cgarryZA/MachineChecked) finds 23 numbered statements in the
paper, and none is linked to a Lean declaration.

## Build and check

```sh
lake exe cache get && lake build
bash tools/fetch_paper.sh                       # the paper's source, from arXiv into .paper/
pipx install machinechecked==0.1.25             # needs TeX Live with latexmk
machinechecked check "$(bash tools/fetch_paper.sh)"
machinechecked view  "$(bash tools/fetch_paper.sh)"   # the paper beside the Lean, in a browser
```

`machinechecked check` reports, for each numbered statement of the paper, whether a Lean
declaration is linked to it and whether Lean proves that declaration from the three standard
axioms. It exits 1 when a linked declaration is missing or unproved. A link says which Lean
declaration is meant; it does not say the declaration states what the paper states. That is a
review, recorded separately.

CI (`.github/workflows/ci.yml`) builds the library, runs `machinechecked check` and prints the
table of statements and statuses in the run's summary.

## The paper is not in this repository

The paper is third-party copyright and may not be redistributed: see
[`paper/README.md`](paper/README.md) for the rights, for where the tools get the paper from, for
the `paper-guard` job that fails CI if a copy is in Git while the repository is public, and for
the map between the statement numbers of arXiv v3 (used here) and of the journal.

## Licence

The Lean code and tools are under the Apache License 2.0 (`LICENSE`). The paper is not covered
by it.
