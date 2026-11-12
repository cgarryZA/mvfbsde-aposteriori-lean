# mvfbsde-aposteriori-lean — project instructions

The Lean 4 formalisation of one paper by other authors: Reisinger, Stockinger and Zhang,
*A posteriori error estimates for fully coupled McKean–Vlasov forward-backward SDEs* (IMA J.
Numer. Anal. 44 (2024); arXiv:2007.07731). `README.md` is the overview and `paper/README.md`
says what may be done with the paper.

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
- **Kernel-checked is not reviewed.** `#print axioms` over `propext`, `Classical.choice` and
  `Quot.sound` certifies the logical trust base, not that a statement says what the paper says.
  Never call a statement verified on the strength of its proof alone. A link in MachineChecked
  is not a review either.
- No `sorry`, `axiom` or `native_decide` in a commit on `main`.

## Statement numbers

Use the numbers of **arXiv v3**, which is the version MachineChecked reads; `paper/README.md`
maps them to the journal's. Name the statement in the docstring of the declaration that states
it ("Theorem 3.2"), so that MachineChecked can suggest the link.

## Build and check

```sh
lake exe cache get && lake build
machinechecked check "$(bash tools/fetch_paper.sh)"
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

While using [MachineChecked](https://github.com/cgarryZA/MachineChecked), raise every bug,
problem, missed opportunity or feature you would have wanted as an issue on its repository: one
issue per item, saying what, why, and when it is done, with a label for its kind (`bug`,
`enhancement`, `cleanup`, `docs`). Search its open issues first. That repository is public:
write each issue generically, with nothing of a private project; show the problem on a
synthetic example.
