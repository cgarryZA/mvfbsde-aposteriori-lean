# Statements brief: Lean propositions for the claims assigned to you

You are a statement author (`claude-author`). For each inventory claim named in your prompt you
write the Lean proposition that says what the paper prints, a witness that its hypotheses can
hold, and (only where your prompt says so) its proof. You do not review your own statements:
independent reviewers will read the paper first and then try to break yours.

Read first: `tools/orchestration/briefs/COMMON.md`; the repository's `CLAUDE.md`;
`/home/user/machinechecked/docs/ASSURANCE.md` ("Map claims to specifications", "Record
reviews") and the example `/home/user/machinechecked/examples/toy-paper` (`claims.json`,
`lean/Toy/PaperSpec.lean`, `lean/Toy/Acceptance.lean`): it shows the shape of everything you
produce. Then the paper passages of your claims (arXiv v3 LaTeX; `audit/claims.json` gives each
claim's lines) with everything they rely on, the readers' digests of the part of the paper
(`audit/notes/intro.md`, `sec2.md`, `sec3.md`, `sec4.md`, `appA2.md`), and
`tools/orchestration/briefs/DESIGN.md`, `audit/READINGS.md` and `audit/FINDINGS.md`.

## Where you work

Your own worktree: `tools/orchestration/mkwt <name given in your prompt> <base branch given in your
prompt>`; edit, build and commit only there (`tools/orchestration/lrun lake build`; commit on its
branch; never push; never touch `/home/user/mvfbsde-aposteriori-lean` or another agent's
worktree). `mkwt` links the Lake packages: no copies of `.lake`, no `lake exe cache get`.

## What to write, per claim

1. **The proposition**, in a module under `MVFBSDE/PaperSpec/` (one module per section or
   appendix part; your prompt names it): `def <name> : Prop := …`, closed (no free variables,
   no section variables), written from the printed statement before you think about a proof.
   - Quantifiers in the printed order; constants asserted to exist exactly where the paper
     asserts them, depending on exactly what the paper lets them depend on.
   - Every hypothesis the paper states, and none it does not. If the printed statement is false
     or cannot be stated without a choice, do not repair it silently: write the printed reading
     as one proposition (to be refuted) and the corrected one as another, and say which choice
     each embodies. `audit/FINDINGS.md` lists the known cases.
   - No junk: where Lean totalises (subtraction on ℕ, division by zero, a maximum or supremum
     over an empty set, an integral of a non-integrable function), state the claim so that the
     junk case cannot make it true or false by accident (quantify over the index instead of
     taking a maximum over a possibly empty range; use extended reals; add nothing the paper
     lacks).
   - Name it after the claim's LaTeX label or content, not its number (numbers differ between
     the arXiv and journal versions). Docstring: one or two sentences in your own words, naming
     the statement with both numbers where they differ ("Lemma A.1"; "Theorem 2.5 of arXiv v3,
     Theorem 2.8 of the journal version"), mathlib style, no history, at most 100 columns.
   - A statement module imports definitions and Mathlib only, never a module under
     `MVFBSDE/Acceptance/`.
2. **The witness**, in the matching module under `MVFBSDE/Acceptance/`:
   `theorem <name>_hypotheses : …` showing the proposition's hypotheses hold together at an
   instance that is not degenerate (not the zero sequence, not the empty range, not a trivial
   space), so that the claim is not vacuous. A proposition with no hypotheses needs none.
3. **The proof**, only if your prompt asks for it: `theorem <name> : PaperSpec.<name> := …` in
   the same Acceptance module, its type exactly the proposition (for a printed claim that is
   false: `theorem <name> : ¬ PaperSpec.<name>`). Three standard axioms only; no `sorry`, no
   `axiom`, no `native_decide`. If you cannot finish a proof, leave the theorem out and say so:
   never weaken the proposition to fit what you can prove.
4. **The inventory**: in your worktree's `audit/claims.json`, give the claim its clauses, e.g.
   `{"name": "as printed", "spec": "MVFBSDE.PaperSpec.<name>", "accept":
   "MVFBSDE.Acceptance.<name>", "witness": "MVFBSDE.Acceptance.<name>_hypotheses"}`; for a
   refuted printed clause `"refute": …` in place of `accept`, and for the corrected clause
   `"corrects": "as printed"`. Leave `accept` out while there is no proof. Change no other
   field of the inventory. List new modules in `machinechecked.toml` (`modules`) if
   `machinechecked check` says they are missing, and import them from `MVFBSDE.lean`.
5. **Your own account**, for the reviewers to read after their verdict, in
   `audit/reviews/accounts/<module>.md` (for example `accounts/Section2.md`; your own file, so
   that branches merge cleanly): a section per proposition with what the paper prints (your
   words), what the proposition says, each representation choice and why it is harmless, and
   what the witness shows. When a later proof or refutation settles a point, update the section
   rather than adding a new one. No marker: you do not write review markers.

## Checks before you report

- `tools/orchestration/lrun lake build` passes, no warnings from your files.
- `tools/orchestration/lrun machinechecked check` in the worktree: your claims read as
  stated (and proved, where you proved them); fix every violation or obligation it reports
  about them, and read its warnings about your propositions (totalised operations, witness
  obligations): each is either fixed or explained in your account.
- Re-read each proposition against the paper once more as an adversary would.
- MachineChecked feedback in your one feedback file, as the common brief says.

Final message (at most 250 words): per claim, the proposition's name and one line on what it
states; the choices you made; what `machinechecked check` says about your claims; anything you
could not do.


## Conventions of this formalisation

- The definitions of the discrete part are in `MVFBSDE/Basic.lean`, `Wasserstein.lean`,
  `Setting.lean`, `Generator.lean`, `SolutionSpace.lean`, `Scheme.lean`, `Estimator.lean`;
  those of Sections 4–5 under `MVFBSDEContinuous/` (`Setting.lean`, `Equation.lean`,
  `Error.lean`, `DeepBSDE.lean`, `Examples5/`); `audit/READINGS.md` lists every reading they
  embody. Build your propositions on them. Do not
  change them: if a definition is wrong or missing for your claim, say so in your report (you
  may add a new definition your claim needs in a new module of your own, with its row for
  `audit/READINGS.md` given in your report).
- Every statement takes `0 < T`, `1 ≤ N` (the paper's `N ∈ ℕ` starts at 1) and
  `[IsProbabilityMeasure P]` explicitly; quantify over the probability space
  (`Ω : Type`, its σ-algebra, `P`, the filtration) inside the proposition, in the printed order
  (DESIGN item 15).
- Adaptedness of the coefficients (`Generator.IsAdapted`) is not part of (H.1) as printed.
  For a result that needs it: one clause "as printed" without it (the proposition the paper
  literally states; give it no `accept`, and a `refute` only for a refutation in the paper's
  class), and one clause "with adapted coefficients" with `"corrects": "as printed"`.
- Constants: in the printed order. Where the paper also says what a constant depends on, that
  is a further clause (`"name": "dependence of the constants"`), stated in the uniform order.
- Inequalities between squared-L² quantities are in `ℝ≥0∞` (`estimator`, `errorSq`, `meanSq`),
  with a positive real constant `C` entering as `ENNReal.ofReal C`.
- Witnesses are built on the concrete settings that exist: the coin spaces and the linear
  generator (`MVFBSDE/Examples/`), the Brownian setting on a complete space
  (`MVFBSDEContinuous/`), the explicit solutions of Section 5 (`MVFBSDEContinuous/Examples5/`).
- Other authors are working on other sections at the same time. Touch the shared files
  minimally: one import line in `MVFBSDE.lean`, the `clauses` of your own claims in
  `audit/claims.json`.
