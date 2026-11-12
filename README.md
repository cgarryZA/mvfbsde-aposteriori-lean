# A posteriori error estimates for fully coupled McKean–Vlasov FBSDEs, in Lean

A Lean 4 + Mathlib formalisation, in progress, of

> C. Reisinger, W. Stockinger and Y. Zhang, *A posteriori error estimates for fully coupled
> McKean–Vlasov forward-backward SDEs*, IMA Journal of Numerical Analysis 44 (2024), 2323–2369,
> [doi:10.1093/imanum/drad060](https://doi.org/10.1093/imanum/drad060),
> [arXiv:2007.07731](https://arxiv.org/abs/2007.07731).

**Status: the definitions of the discrete part are in Lean, unreviewed; one lemma is accepted.**
The claim inventory (`audit/claims.json`) lists 302 claims of the paper: its 22 numbered
statements, the definitions and standing settings, the claims made in running text, and 122
steps of its proofs. The setting of Sections 2 and 3 is defined (the grid, the driving
martingale, Assumption (H.1), the solution space, the scheme, the estimator), with every
departure from the printed text listed in [`audit/READINGS.md`](audit/READINGS.md); none of
these definitions has a review yet. Lemma A.1 (a discrete Grönwall inequality) is stated,
proved and reviewed. No theorem of Sections 2 to 4 is stated, and no scope decision is
reviewed. `machinechecked check` prints the current count of every status; that output, not
this paragraph, is the record.

**Who reviews.** Statements are written by an AI author and reviewed by AI reviewers of the same
model family, each in a separate session that reads the paper and locks its reading before
MachineChecked shows it the Lean. MachineChecked refuses such a review by default and the
maintainer accepts it explicitly (`review promote --accept-same-family`). "Accepted" in this
repository therefore means: proved in Lean, and judged faithful to the paper by such a
reviewer. No human has reviewed a statement.

[`PLAN.md`](PLAN.md) is the plan of record: what is done, what is next, and how the work is
run. [`audit/FINDINGS.md`](audit/FINDINGS.md) lists what reading the paper turned up: statements
that are false as printed, gaps in printed proofs, and readings the text leaves open. Two
independent readings agree on each; none is established in Lean yet.

## The two versions of the paper

The journal version is arXiv v3 after copy-editing (the journal's revision is dated 19 May 2023,
arXiv v3 7 June 2023). A comparison of the two, statement by statement and display by display,
found the same mathematics in both: the same hypotheses, conclusions, constants and proofs. They
differ in the numbers of twelve statements (`paper/README.md` has the map) and in typesetting,
which matters in one place: a parenthesis in the stability estimate of Proposition 2.1 (journal:
Proposition 2.4) is left open in arXiv v3 and closed in the wrong place in the journal.

MachineChecked reads arXiv v3, the version whose source can be read, so the audit on `main` is
an audit of both. The branch `arxiv-v3` holds the same audit and has no other content yet.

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
