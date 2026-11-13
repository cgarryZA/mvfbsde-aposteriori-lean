# Running the work with several agents

`PLAN.md` says what is to be done and how one claim goes through the audit. This folder holds
what an orchestrating session hands to the agents it starts.

- `briefs/COMMON.md`: the rules every agent reads first.
- `briefs/DESIGN.md`: how the paper is read (the orchestrator's decisions; `audit/READINGS.md`
  is their record against the definitions).
- `briefs/STATEMENTS.md`: for an author of Lean propositions.
- `briefs/REVIEW.md`: for an independent reviewer, through `machinechecked review`.
- `briefs/VERIFY.md`: for a reader asked to refute a finding about the paper.
- `mkwt NAME [BASE]`: a Git worktree for one agent, sharing the Lake packages.
- `lrun CMD…`: runs a Lean build while holding one of two build slots.

The briefs were written for a cloud session: they name the checkout as
`/home/user/mvfbsde-aposteriori-lean`, MachineChecked's sources as `/home/user/machinechecked`,
and working files under `$S/rsz/` in the session's scratch directory (`reviews/`, `verify/`,
and `mc-feedback/` for agents without a worktree). Each agent keeps its MachineChecked feedback
in one file, `audit/notes/mc-feedback/<agent>.md`; the orchestrator files its items, records
them in `audit/notes/mc-feedback/FILED.md` and deletes the file.

Give each agent the scratch path in its prompt, with its name, its worktree and its claims or
review units; adjust the paths if the session's differ. An agent's prompt is short: who it is,
the briefs to read, its assignment, and what to press on.

Two rules for the orchestrator, learned the hard way: push every agent branch as soon as its
agent reports, and put review exports and feedback files into the repository (or file them)
before doing anything else.
