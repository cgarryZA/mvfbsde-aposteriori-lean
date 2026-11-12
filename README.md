# A posteriori error estimates for fully coupled McKean–Vlasov FBSDEs, in Lean

A Lean 4 + Mathlib formalisation, in progress, of

> C. Reisinger, W. Stockinger and Y. Zhang, *A posteriori error estimates for fully coupled
> McKean–Vlasov forward-backward SDEs*, IMA Journal of Numerical Analysis 44 (2024), 2323–2369,
> [doi:10.1093/imanum/drad060](https://doi.org/10.1093/imanum/drad060),
> [arXiv:2007.07731](https://arxiv.org/abs/2007.07731).

**Status: nothing is formalised yet.** The library `MVFBSDE` declares nothing. The claim
inventory (`audit/claims.json`) holds the paper's 22 numbered statements, none of them stated in
Lean. `machinechecked check` prints the current count of every status; that output, not this
paragraph, is the record.

## Two versions of the paper, two audits

The journal version differs from arXiv v3, which is the version whose source can be read here.

| Branch | Audits | Text shown |
|---|---|---|
| `main` | the statements of the journal version | arXiv v3, with a clause for each version where the journal states a claim differently |
| `arxiv-v3` | arXiv v3 as printed | arXiv v3 |

The Lean library is the same on both branches. They differ in `machinechecked.toml` and in
`audit/` (the inventory and the reviews).

## Build and check

```sh
lake exe cache get && lake build
pipx install machinechecked==0.1.25             # needs TeX Live with latexmk
machinechecked check                            # every claim's status, for CI
machinechecked view                             # the paper beside the Lean, in a browser
```

[MachineChecked](https://github.com/cgarryZA/MachineChecked) reads `machinechecked.toml`,
downloads the paper's source from arXiv into `.machinechecked/` (ignored by Git), and assesses
each claim of the inventory:

- its **Lean statement**, a closed proposition under `MVFBSDE.PaperSpec`;
- its **proof**, a theorem under `MVFBSDE.Acceptance` whose type is exactly that proposition,
  from the three standard axioms;
- its **reviews** (`audit/reviews/`): whether the proposition, and each definition it depends
  on, says what the paper says. A proof is not a review, and a review by the statement's author
  is not independent.

`machinechecked check` fails on a violation: a statement of the paper missing from the
inventory, a passage that changed, a proof that is missing, uses `sorry` or a further axiom.
CI (`.github/workflows/ci.yml`) builds the library and runs it.

## The paper is not in this repository

The paper is third-party copyright and may not be redistributed: see
[`paper/README.md`](paper/README.md) for the rights, for where the tools get the paper from, for
the `paper-guard` job that fails CI if a copy is in Git while the repository is public, and for
the map between the statement numbers of arXiv v3 (used here) and of the journal.

## Licence

The Lean code and tools are under the Apache License 2.0 (`LICENSE`). The paper is not covered
by it.
