# mvfbsde-aposteriori-lean — project instructions

The Lean 4 formalisation of one paper by other authors: Reisinger, Stockinger and Zhang,
*A posteriori error estimates for fully coupled McKean–Vlasov forward-backward SDEs* (IMA J.
Numer. Anal. 44 (2024); arXiv:2007.07731). `README.md` is the overview, `paper/README.md` says
what may be done with the paper, and **`PLAN.md` is the plan of record: read it first.**

## Rules that do not bend

- **The paper is not ours and is never redistributed.** No copy of it, and no long passage of
  it, goes into a commit: not the PDF, not its LaTeX, not the reader MachineChecked writes. The
  one exception is `paper/private/` while the repository is private (`paper/README.md`). Do not
  weaken, skip or delete the `paper-guard` job or `tools/check_paper_guard.sh`. State the
  mathematics in your own words and cite the paper by statement number.
- **Write as if this repository were public.** It is private now and may be published. Nothing
  of any unpublished project goes into it: no names, declarations, statements, review text or
  manuscript lines of another formalisation or of an unpublished paper.
- **Only the paper as written.** Formalise the statements the paper prints, and what their
  proofs need. Do not add results that go beyond it.
- **Never change a statement to fit a proof.** A Lean statement of a claim says what the paper
  prints. A printed claim that is false is refuted beside a corrected statement. When in doubt,
  under-claim, and say so.
- **Adaptedness of the coefficients is a standing assumption of the paper** (owner's decision,
  issue #20). (H.1) does not print it, so each affected claim keeps a clause without it and a
  clause with `Generator.IsAdapted`; the second is the paper's claim. A counterexample with
  coefficients that are not adapted shows that the printed list of hypotheses is not
  sufficient: its clause carries `refute_scope: "outside-standing-assumptions"` in
  `audit/claims.json` and is never reported as a refutation of the paper. The same field marks
  any other refutation whose counterexample lies outside what the paper assumes at that place.
- **For claims of existence the solution space is the grid one, as a correction.** Definition
  2.1 asks the martingale conditions on all of `[0, T]`; with that space the existence claims
  are false (refuted in Lean), so the corrected clauses of Lemma 2.3, Proposition 2.4 and
  Theorem 2.5 ask them at the grid times and say so in their `reason`. For claims about all
  solutions (stability, uniqueness, the estimates) the grid space contains the printed one and
  the statement is the stronger.
- **Kernel-checked is not reviewed.** `#print axioms` over `propext`, `Classical.choice` and
  `Quot.sound` certifies the logical trust base, not that a statement says what the paper says.
  Never call a statement verified on the strength of its proof alone. A link in MachineChecked
  is not a review either.
- No `sorry`, `axiom` or `native_decide` in a commit on `main`.

## The audit

MachineChecked's full assessment (`machinechecked.toml`) is the acceptance test, and the process
is run from it. Its guides are the reference: `docs/ASSURANCE.md` (inventory, specifications,
acceptance theorems, review markers), `docs/REVIEWING.md` (the review protocol) and
`docs/AGENTS.md` (commands for agents) of the MachineChecked repository.

- `audit/claims.json` is the inventory: every claim of the paper, with its passage pinned by a
  digest, its scope, and its clauses. Edit only the scope and clause fields.
- `MVFBSDE/PaperSpec/` holds the statements: one closed proposition for each clause, written
  from the paper before any proof. `MVFBSDE/Acceptance/` holds the proofs: a theorem whose type
  is exactly the proposition. A statement module never imports a proof module.
- `audit/reviews/` holds the reviews. An independent reviewer goes through `machinechecked
  review` (the paper is read and the reading locked before the Lean is shown); the maintainer
  promotes reports with `machinechecked review promote`, which writes the marker and archives
  the report under `reports/`. Nobody writes a marker by hand. The author's account of a
  statement goes into `accounts/`, without a marker. `PLAN.md` says how the review files must
  be laid out for promotion.
- The reviewers are AI models of the author's family. MachineChecked refuses their reports
  unless the maintainer passes `--accept-same-family`. Say so wherever a status is reported:
  "accepted" here is not a human review.
- A claim counts as established only when `machinechecked check` says so. Report its words.

The journal version is arXiv v3 after copy-editing: a comparison found the same mathematics in
both, different numbers for twelve statements (`paper/README.md`), and one difference of
typesetting that changes a statement read literally (the parenthesis of the drift term in
Proposition 2.1, which the journal numbers 2.4). So one audit, of arXiv v3's text, covers both.
Where the two printings of a statement differ, the claim has a clause for each. A printed
statement that is false is refuted beside the corrected one.

## Statement numbers

Use the numbers of **arXiv v3**, which is the version MachineChecked reads; `paper/README.md`
maps them to the journal's. Name the statement in the docstring of the declaration that states
it ("Theorem 3.2"); where the journal's number differs, give both ("Theorem 4.2 of arXiv v3,
Theorem 4.3 of the journal version").

## Build and check

```sh
lake exe cache get && lake build
machinechecked check
bash tools/check_paper_guard.sh private
```

`lake build` is authoritative. The toolchain and the Mathlib revision are pinned in
`lean-toolchain` and `lakefile.toml`.

## Style

- Docstrings are mathlib-style: one or two sentences on the mathematical object. Do not narrate
  the proof event, the history of a change or audit status ("proved here", "machine-checked",
  "verified", "formerly"). Lines at most 100 columns.
- Prefer version-robust tactics (`gcongr`, `nlinarith`, `linarith`, `omega`, `simp`,
  `field_simp`).

## MachineChecked feedback

The whole process is meant to be guided from
[MachineChecked](https://github.com/cgarryZA/MachineChecked). Raise as an issue on its
repository every bug, problem, missed opportunity or feature you would have wanted, and every
check you made of a statement or a proof by other means (a script, a hand comparison, another
tool): such a check should become a workflow of MachineChecked. One issue per item, saying what,
why, and when it is done, with a label for its kind (`bug`, `enhancement`, `cleanup`, `docs`).
Search its open issues first. That repository is public: write each issue generically, with
nothing of a private project; show the problem on a synthetic example.
