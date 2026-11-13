## Link reading-ledger rows to the Lean theorems that justify them
kind: enhancement
what: A readings ledger (a table of interpretation choices: "the paper says X, the Lean encodes Y, because Z") is free text. When a row's justification becomes a proved bridge theorem ("Y implies X under H", or a counterexample showing they differ), nothing ties the row to the declaration, checks that it exists, shows its statement, or distinguishes a row resting on a proved bridge from a row resting on an argument in prose.
why: An auditor deciding whether a Lean statement says what the paper says needs to know which encoding choices are conventions and which are backed by a kernel-checked relation; today this is a manual grep of declaration names cited in prose.
done when: a ledger row can name bridge declarations; `check` resolves them, fails on a missing name, prints their axioms, and the reader shows each row as "bridged (theorem)" or "argued (prose)".
example: Row "martingale on the grid vs on [0,T]" cites `Foo.grid_of_continuous` and `Foo.not_continuous_of_grid`; renaming the first should make `check` fail.
context (private, will not be published): rows 18, 21, 22, 44, 47, 48 of audit/READINGS.md now cite theorems in MVFBSDE/Bridges and MVFBSDEContinuous/Bridges; I checked by a shell loop that every cited name exists.

## Mark a bridge's direction (which side is broader) and scope
kind: enhancement
what: A bridge between a Lean definition and the paper's object is usually one-directional ("the paper's notion implies the Lean one", so uniqueness transfers and existence does not) or holds only under extra hypotheses (a modulus of continuity, a product-space extension). There is no structured place to record direction and hypotheses, so the effect on each statement that uses the definition (under- or over-claim) is worked out by hand per statement.
why: Whether a statement over the Lean object is stronger or weaker than the printed one depends on the direction of the bridge and on whether the object appears in a hypothesis or a conclusion; a tool could propagate this.
done when: a bridge record carries direction (implies / implied by / equivalent), hypotheses, and the definitions it relates; `check` lists, for each statement using a bridged definition, whether it is an under- or over-claim in that parameter.
example: Definition `SpaceA` (Lean) contains `SpaceB` (paper); a theorem "every element of SpaceA with property Q is unique" is reported as implying the printed uniqueness, and "there exists an element of SpaceA" as not implying the printed existence.
context (private, will not be published): the grid-martingale bridge (row 22) transfers uniqueness, not existence; the Brownian extension (row 44) transfers instances only through a product space.
