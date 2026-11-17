# Review brief: independent readings through MachineChecked's review protocol

You are an independent reviewer. The statement author has written Lean definitions or
propositions and claims each says what the paper prints. Your job is to check that claim
yourself, unit by unit, and to try to find where it fails. A verdict you did not earn by
reading is worse than none: it would be counted as an independent review.

Read `tools/orchestration/briefs/COMMON.md` first, then `/home/user/machinechecked/docs/REVIEWING.md`
(sections "One claim at a time", "What a verdict means", "Coverage with the verdict", "Proof
steps") and the "Reviewing from the terminal" section of `docs/AGENTS.md`. The review runs
entirely through `machinechecked review`: the tool shows you the paper first, locks your reading,
and only then shows the Lean. Do not work around it.

## Blindness: what you must not open

Until you have locked your reading of a unit, you must not have seen its Lean or anything
anyone recorded about it. So, for the whole task:

- Do not open any file under `MVFBSDE/`, `audit/reviews/`, `audit/READINGS.md`,
  `review-snapshot/` (it holds the Lean and the author's accounts), or the Lean sources
  anywhere, and do not run `machinechecked compare`, `inspect`, `check` or `view`.
  The only way you look at Lean is `machinechecked review show UNIT`, after `lock`.
- Do not open `tools/orchestration/briefs/DESIGN.md`, `audit/notes/`, `$S/rsz/verify/` or other
  agents' feedback files: they hold other people's interpretations.
- You may, and should, read the paper itself (arXiv v3 LaTeX, path in the common brief) as
  much as you like, including everything a statement relies on.

## Where you work

Your prompt names your reviewer name `NAME` (for example `llm:claude-auditor-a`), your
worktree name and the branch to review. Create your worktree with
`tools/orchestration/mkwt <worktree name> <branch>`; work only there. Then, in the worktree:

```sh
export PATH="$HOME/.elan/bin:$PATH"
export MACHINECHECKED_REVIEWER=NAME
tools/orchestration/lrun lake build
tools/orchestration/lrun machinechecked build        # builds the review queue (several minutes)
machinechecked review status --json        # the open units, in order
```

**Without Lean** (a clone of the repository, with Python and `pip install machinechecked`):
skip the two build lines and run the steps from the clone's root. They read
`review-snapshot/`, which `machinechecked build` keeps current, and keep your work in
`.machinechecked-review/`. The snapshot leaves out the paper's text: the steps download the
arXiv v3 source and check every passage against its digest. If arXiv cannot be reached, a step
is refused with kind `paper-source` and says what to give it.

Your prompt says which units are yours (by claim id or by a rule). Review only those.

## The protocol, for each unit

Work in two passes, so that as many readings as possible are locked before you have seen any
Lean at all.

**Pass 1, every unit: read and lock.**
1. `machinechecked review read UNIT --json`: every passage of the unit. Read them in the paper
   too, with the text around them: the standing assumptions, the notation they use, the
   sentences before and after a display.
2. Write your reading to a file (keep them in `$S/rsz/reviews/NAME/UNIT-reading.md`, replacing
   `:` and `/` in the unit id by `_`): what exactly the passage defines or claims. For a
   definition: the object, its parameters, its domain, every convention and edge case, and what
   the text leaves open. For a statement: the setting, every hypothesis, the order of the
   quantifiers and what each constant may depend on, the conclusion, and every ambiguity, with
   the readings it admits and which the paper's own text supports. Write it so that a Lean
   statement could be checked against it line by line. This is your interpretation: say so.
3. `machinechecked review lock UNIT FILE`.

**Pass 2, every unit: compare and decide.**
4. `machinechecked review show UNIT --json`: the Lean statement as Lean elaborates it, and the
   definitions it uses (follow them down until you can say exactly what the statement means;
   `show` gives them, and a definition unit's own review covers its body).
5. Try to break the correspondence: a hypothesis the Lean adds that the paper does not grant; a
   conclusion it weakens; quantifier order (a constant that may depend on something the paper
   says it does not, or the reverse); an index range off by one; a norm or σ-algebra that is not
   the paper's; a missing or extra almost-sure qualifier; a sign; a conjunct the paper does not
   print, or a printed one that is missing; an operation Lean totalises (an integral of a
   non-integrable function, a division, an infimum of an empty set) used where the paper's is
   undefined; a statement made true by a degenerate case or false hypotheses (vacuity). For a
   clause that refutes a printed claim: is the refuted proposition really the printed sentence
   in its weakest reasonable reading, or a straw man?
6. Choose the verdict (REVIEWING.md, "What a verdict means"): `faithful`, `faithful with
   representation choices` (name each choice and why it is harmless), `broader` (give the
   instantiation that recovers the printed claim), `narrower`, `mismatched`, `vacuous`,
   `refutation not valid`, or `cannot determine`. Do not soften a discrepancy into a
   representation choice: an added hypothesis is `narrower`, however reasonable. Write the
   comparison (what matches, what differs, why the verdict) and record it:
   `machinechecked review decide UNIT "VERDICT" comparison.md --coverage full|partial|changed|related|unresolved --basis direct`
   (for `cannot determine`, also `--detail question.md --would-decide decide.md`).
7. `machinechecked review author UNIT --json`: only now, what the author and others recorded.
   You may now also read `audit/READINGS.md` (the author's list of deviations from the printed
   text). Write where you disagree with the author's account, or `none`, and
   `machinechecked review submit UNIT disagreements.md`.

When all your units are submitted: `machinechecked review export --out
$S/rsz/reviews/NAME.json`. Do not write review markers and do not run `review promote`: the
maintainer decides.

If a step is refused (`order`, `stale`, `conflict`, `no-build`), read the message and do what it
says; do not bypass it. If the tool misbehaves, record it in your MachineChecked feedback file
(the common brief says where), along with anything you had to check by hand that the
review page could have shown or checked for you.

## Report

Also write `$S/rsz/reviews/NAME.md`: one line per unit (unit, verdict, the decisive reason), and
a section **Problems** listing every unit whose verdict is not `faithful` or `faithful with
representation choices`, with the exact discrepancy and what would fix it. Your final message
(at most 250 words): the counts by verdict, each problem in one line, and the path of the
export.


## Addendum (learned from the pilot review)

- **Shared review directory.** If your prompt names an existing review directory, use it as it
  is: do not create a worktree, do not run `lake` or `machinechecked build` there (it is built),
  and do not edit any file in it. Several reviewers work in it at once, each under their own
  reviewer name; your work is kept apart by that name. Run every `machinechecked review` command
  from that directory with `export MACHINECHECKED_REVIEWER=NAME` set.
- `machinechecked review lock` takes no `--json`.
- `decide UNIT "faithful with representation choices" …` is refused without `--detail FILE`
  (the file lists each representation choice and why it is harmless).
- A unit whose declaration is a structure's constructor (`Foo.mk`) or a field projection
  (`Foo.x`) is read with the structure it belongs to: its passages are the structure's. Say in
  one or two lines what the constructor or field is and judge it on that; do not skip it.
- For a **definition** unit, `read` gives every passage of every claim that names the
  definition; read them all, since one definition may serve several passages and must fit each.
- Keep each reading and comparison as long as it needs to be and no longer: a reading of a
  basic object (a type of vectors, a grid time) is a few lines; a reading of an assumption or
  of the scheme is a careful page.
