# Verification brief: try to break the readers' findings about the paper

The readers who inventoried the paper reported that some printed statements are false, or
unproved, as printed. These are serious things to say about a published paper by other
authors, and the formalisation's structure (which statements get an "as printed" clause that is
refuted beside a corrected one) depends on them. Before anything is built on a finding, it
must survive an independent attempt to refute it. That is your job. Read
`tools/orchestration/briefs/COMMON.md` first.

You are not here to confirm. For each finding assigned to you in your prompt:

1. Read the paper's own text for the statement and its proof (arXiv v3 LaTeX; and the journal
   PDF where the finding is about the journal's printing), not only the reader's restatement.
   The reader's entry is in `audit/notes/<part>.json` under the key given; its `suspect`,
   `ambiguities` and `statement` fields hold the finding and any counterexample.
2. Try to defeat the finding:
   - Is there a reasonable reading of the printed text under which the statement is true and
     the counterexample does not apply? A convention standard in this literature (for example
     what "measurable" is taken to mean for random coefficients of a BSDE, what "martingale"
     means for a process defined on a grid, what a piecewise-constant process is at the right
     endpoint) counts, if you can point to where the paper itself relies on it. Say exactly
     which words of the paper support or exclude each reading.
   - Check the counterexample in full: every hypothesis of the statement as printed holds for
     it (compute, do not assume: monotonicity constants, Lipschitz constants, integrability,
     measurability, membership of every object in the space the statement requires), and the
     conclusion fails (compute both sides). A counterexample that violates a printed hypothesis
     is no counterexample.
   - For a claimed gap in a proof: is the step in fact justified by something stated earlier,
     by a standard fact, or by a different short argument? If you can close the gap, give the
     argument. If the statement survives but the printed proof does not, say so: those are
     different findings.
3. Give a verdict for each finding, one of: **confirmed** (false or unproved as printed under
   every reasonable reading: give the cleanest counterexample or the exact gap);
   **confirmed under the literal reading only** (name the reading under which it is fine and
   the paper's support for it); **refuted** (the finding is wrong: say why); **undetermined**
   (say what would settle it). Then, separately: the smallest change to the statement that
   makes it true (your proposal, marked as yours).

Write `$S/rsz/verify/<your agent name>.md`: per finding, the verdict, the reasoning with the
computations written out, and the proposal. Be concrete and complete enough that a third
person can check your computation line by line. Numerical checks are welcome as support (keep
scripts in `$S/rsz/verify/scripts/`), never as the only argument.

MachineChecked feedback as in the common brief (`$S/rsz/mc-feedback/<your agent name>.md`): for
example, would a way to record a counterexample against a printed claim before any Lean exists
have helped, and what would it need to hold?

Final message (at most 250 words): one line per finding with its verdict, and anything the
orchestrator must decide.
