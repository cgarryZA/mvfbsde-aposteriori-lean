## `review read` for a definition repeats the same passages for each unit; offer one batch read
kind: enhancement
what: Eighteen definition units of one subsection returned largely the same passages (one unit
returned nine passages, most shared with five others). There is no way to read a group of units'
passages once, or to lock several readings that share a setting in one step.
why: A reviewer of a block of related definitions re-reads and re-parses identical text, and must
paste the same "setting" paragraph into every reading by hand; a shared, locked "setting reading"
referenced by several units would be cleaner and auditable.
done when: `review read --units A,B,C` (or a section filter) prints each distinct passage once with
the units that use it, and a reading can include a locked shared preamble by reference.
example: definitions `Foo.step`, `Foo.path`, `Foo.limit` all cite the same paragraph of Section 3;
one command shows that paragraph once, tagged with the three units.
context (private, will not be published): Section 5.1 definitions of the LQ example.

## `review show --json` is very large; add a compact text view of declaration sources
kind: enhancement
what: `show --json` for a two-line definition is tens of kilobytes (math trees, segment maps,
expansions); I had to write a script to extract `lean_source.text` of the unit and of each used
definition. A structure's constructor unit shows only the elaborated type, not the structure's
field names or source, so I read the source file to confirm the field list.
why: Reviewers compare text; a compact view reduces errors and the temptation to read source
files directly (which the blindness rules otherwise discourage).
done when: `review show UNIT --format text` prints the unit's source and, recursively, each used
definition's source once; for a constructor or projection unit, it prints the structure's source.
example: unit `def:Pkg.IsGood.mk` shows `structure IsGood ... where field1 : ... field2 : ...`.
context (private, will not be published): IsPicardUpdate.mk, IsPicardUpdate.

## Check equation numbering of a section automatically
kind: enhancement
what: The brief asked me to verify that a section's equations are numbered (5.1)-(5.12) in source
order; I did it by hand with grep over begin{equation}/align/subequations, \nonumber, and a custom
\bb macro.
why: Statement numbers are how the audit cites displays; a tool that already parses the LaTeX
should print the computed number of each labelled display (including subequations and custom
equation macros).
done when: a command lists, for a section, each numbered display with its computed number, label
and line.
example: Section 2 of a toy paper with `\def\be{\begin{equation}}`, one subequations block and one
starred align; output: (2.1) eq:a l.10, (2.2) eq:b l.20, ...
context (private, will not be published): Section 5 of the paper.

## Flag a parameter that totalises a paper quantity (definitions taking a mean as an argument)
kind: enhancement
what: Several definitions take a quantity the paper defines (a mean of the solution) as a free
function argument. Nothing in the review page flags that the linkage must be made by every
statement that uses the definition; I checked it by reading.
why: A free parameter in place of a defined quantity is harmless in the definition but becomes a
silent generalisation if a statement forgets to constrain it.
done when: for a definition unit, `show` lists function-typed parameters, and for each statement
that uses the definition, whether a hypothesis constrains the argument passed.
example: `def drift (m : ℝ → ℝ) (t x : ℝ) := -(x + m t)`; theorem `foo` uses `drift m` with no
hypothesis on `m`: flagged.
context (private, will not be published): lqXi/lqDrift/lqXMS with the mean m.
