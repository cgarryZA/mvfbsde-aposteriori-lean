# Formalising Reisinger–Stockinger–Zhang in Lean: common brief

Read this whole file before your own brief. `$S` stands for the scratch directory of the
session that runs you; the orchestrator gives its path in your prompt.

## The project

We are formalising, in Lean 4 with Mathlib, one paper by other authors: C. Reisinger,
W. Stockinger, Y. Zhang, *A posteriori error estimates for fully coupled McKean–Vlasov
forward-backward SDEs*, IMA J. Numer. Anal. 44 (2024), arXiv:2007.07731. The work is audited
with MachineChecked, a tool that shows a paper beside its Lean formalisation and says, claim by
claim, what is established. The whole process is meant to be guided from MachineChecked; where
it cannot be, we record what was missing (see "MachineChecked feedback" below).

- Lean repository: `/home/user/mvfbsde-aposteriori-lean` (private; branch `main`). Read its
  `CLAUDE.md` and `paper/README.md` first: their rules bind you.
- The paper in two versions:
  - **arXiv v3**, LaTeX: `/home/user/mvfbsde-aposteriori-lean/.machinechecked/sources/RSZ/mft_fbsde_revision.tex`
    (there after one `machinechecked check`)
    (one file, 6355 lines, many commented-out lines starting with `%`: ignore those). This is
    the version MachineChecked reads, and line numbers always refer to this file.
  - **The journal version**, PDF:
    `/home/user/mvfbsde-aposteriori-lean/paper/private/reisinger-stockinger-zhang-imanum-drad060.pdf`.
    It numbers statements differently and has changes; `paper/README.md` maps the numbers.
- The inventory of the paper's claims is `audit/claims.json` (ids, passages, scopes, clauses);
  `machinechecked check --json` gives each claim's status (`claims[].id`, `claims[].number`,
  `claims[].status`). MachineChecked prints the paper's "(H.1)", "(H.2)" as "Assumption 1",
  "Assumption 2".

## Rules that do not bend

1. **The paper is other people's copyright.** Never copy it, or a long passage of it, into any
   file of the repository. In your own working files (under `$S/rsz/`) state mathematics in your
   own words, cite by statement number or line number, and quote at most a short phrase.
2. **Read only what this project may use.** Mathlib (under `.lake/packages/mathlib`), the public
   libraries the orchestrator names in your prompt, and MachineChecked's sources and docs. Do
   not open any other repository on the machine: one may hold unpublished work, which must not
   influence or leak into this project.
3. **Only the paper as written.** Report what the paper says, not what it should say. Where a
   printed claim looks false, incomplete or ambiguous, say so precisely and separately; never
   silently repair it.
4. **Kernel-checked is not reviewed; a restatement is not the paper.** Mark every
   interpretation you make as yours.
5. Unless your brief says otherwise: do not edit any file of the repository (your feedback
   file below excepted), do not run `git` commands that change anything, and do not run `lake`.
6. No model names, session links or personal names in any file you write.

## MachineChecked

- Command: `machinechecked` (version 0.1.25); put `~/.elan/bin` on `PATH` first
  (`export PATH="$HOME/.elan/bin:$PATH"`). Guides: `/home/user/machinechecked/docs/AGENTS.md`
  (commands for agents), `REVIEWING.md` (the review protocol), `ASSURANCE.md` (the full
  assessment: inventory, specifications, acceptance theorems, review markers),
  `SOURCE_REGIONS.md`, `DATA_MODEL.md`; skill: `/home/user/machinechecked/skills/machinechecked/SKILL.md`.
- **MachineChecked feedback (standing rule from the project's owner).** Whenever (a) MachineChecked
  gets something wrong or fails, (b) you had to do by hand, or with another tool, something a
  paper-to-Lean audit tool could have guided or checked (finding claims, deciding scope,
  comparing two versions, checking that a statement is not vacuous, checking a statement's
  meaning, planning proofs, handing work between agents, anything), or (c) you see a feature that
  would have saved you time: append an item to your one feedback file,
  `audit/notes/mc-feedback/<your agent name>.md` in your worktree, committed on your branch (if
  you work without a worktree, for instance in a shared review directory, write it to
  `$S/rsz/mc-feedback/<your agent name>.md` instead and the orchestrator commits it):

  ```
  ## <one-line title>
  kind: bug | enhancement | docs | cleanup
  what: <what happened or what is missing>
  why: <why it matters to someone auditing or formalising a paper>
  done when: <observable condition>
  example: <a SYNTHETIC example: invented theorem names and text, nothing of this paper or project>
  context (private, will not be published): <what you were doing here>
  ```

  The MachineChecked repository is public, so the title, what, why, done-when and example must
  be generic. The orchestrator files the issues (or comments on existing ones), records one line
  per item in `audit/notes/mc-feedback/FILED.md` and deletes your file; do not file them
  yourself.

## Reporting

Write your outputs where your brief says. Your final message to the orchestrator is a summary of
at most 300 words: what you produced (paths), the counts, and the few things the orchestrator
must decide or know. Raw findings belong in the files, not the message.
