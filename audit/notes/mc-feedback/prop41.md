## Statement-number check misfires on "N of the journal version"
kind: bug
what: The docstring check reads every "Proposition 4.2" in a docstring as a citation of the audited
version, also when the text says "(Proposition 4.2 of the journal version)". It then warns that
the audited version's 4.2 is a theorem. A project rule that asks for both numbers in every
docstring produces one false warning per declaration.
why: Real misnumberings get lost among the false ones. Authors are pushed to drop the second
number that the project rule asks for.
done when: A number qualified by a named other version (configurable phrase, e.g. "of the journal
version") is checked against that version's numbering map or skipped, and not against the audited
version.
example: docstring "Lemma 3.1 (Lemma 3.4 of the journal version)" in a project whose audited
version has no 3.4: no warning.
context (private, will not be published): every Section 4 declaration of this project, including
the new acceptance theorem for the time error.

## Record a proof that bypasses a flawed printed proof
kind: enhancement
what: A claim can be accepted while its printed proof is known to be flawed and the Lean proof takes
another route (here, through a later theorem of the paper instead of the appendix lemma). The
inventory has no field that says "accepted by a route other than the printed proof", and none that
links the flawed proof-step claims to the accepted claim.
why: A reader of the report sees "accepted" next to proof steps marked flawed. Nothing says that
the acceptance does not depend on them, or which printed results it uses instead.
done when: A clause can name its route (printed proof, or a list of other claims it relies on). The
report shows the claim as accepted "by another route", lists those claims, and shows the printed
steps as not used.
example: Theorem 5 is proved from Theorem 3 and Lemma 2, while the printed proof's step (5.4) is
false. The report shows "Theorem 5: accepted (route: Theorem 3, Lemma 2; printed proof not used)".
context (private, will not be published): Proposition 4.1 proved through Theorem 3.2, while
Lemma A.3's printed proof drops cross terms.

## Check a hand-classified proof step against the paper by the same review flow
kind: enhancement
what: I classified four printed proof steps by hand (gap, false step with counterexample, routine,
correct), with line numbers, in a notes file. MachineChecked has `step:` review units, but an
author cannot attach a proposed classification and counterexample to them. A reviewer would then
read the paper first and confirm or reject each one.
why: The classifications of printed steps are audit findings. Today they live in free text and are
never reviewed by the independent protocol.
done when: `machinechecked review` accepts an author's proposed verdict for a `step:` unit (kind,
one-line reason, optional counterexample). It hides the proposal until the reviewer has locked a
reading, and records agreement or disagreement.
example: step "(2.7) uses E[A B] = 0" proposed as "false step: A = B = W_1 gives E[AB] = 1";
the reviewer confirms after reading.
context (private, will not be published): the cross-term steps of Lemma A.3 at lines 5541, 5707,
5926, 5972.

## Long `check` for a one-clause change
kind: enhancement
what: After adding one `accept` field and one Lean module, `machinechecked check` took 7.5 minutes,
and `check --json` as long again. No mode re-checks one claim against a fresh build.
why: When several agents share a machine, each acceptance costs two full checks.
done when: `machinechecked check --claim ID` (or `--json` from the same run as the text report)
re-assesses one claim and its obligations in seconds when the rest of the evidence is unchanged.
example: `machinechecked check --claim T:thm:main --json` after adding the proof of T:thm:main.
context (private, will not be published): accepting `time_error_adapted`.
