## Show the denominator of a printed formula and whether a hypothesis makes it nonzero
kind: enhancement
what: When a statement's formula divides by an expression, the review page could list each division in the elaborated statement and say whether the statement's hypotheses or conjuncts guard it; I had to find the denominators and check the guard (an equivalence of a cosh/sinh condition with "no zero on an interval") by hand and with a script.
why: Lean's total division makes an unguarded formula true or false for reasons the paper does not intend; a reviewer needs to see each unguarded division.
done when: `review show` lists the divisions (and interval integrals) of the statement with "guarded by hypothesis H / conjunct C / unguarded".
example: a statement `f t = a t / b t` with hypothesis `0 < g T`; the page reports "division by `b t`: unguarded by name; hypothesis `0 < g T` mentions related symbols".
context (private, will not be published): mean-of-Y formula units of a Section 5 example.

## Read a unit once for several clauses of one claim
kind: enhancement
what: Four (and three) units shared one passage; I had to run `read` and `lock` for each with the same reading file. A batch lock of one reading for all clauses of a claim, with the clause list shown, would save steps and make clear the reading was written before any clause was seen.
why: claims with several clauses (printed, corrected, scoped) are common in audits.
done when: `review lock --claim CLAIM reading.md` locks the reading for every open unit of that claim and reports which.
example: claim `thm:sum` with clauses `sum_as_printed`, `sum_nonneg` locked together.
context (private, will not be published): Section 5.1 units.

## Compact text output for `review show`
kind: enhancement
what: `review show --json` is very large (segment trees per token); I wrote a script to print the statement and each definition's value and fields. A `--text` mode printing statement, and definitions (doc, signature, value, structure fields) would do.
why: the reviewer needs to read definitions down to the bottom quickly.
done when: `review show UNIT --text` prints statement and the definitions it uses in plain Lean text.
example: a unit using `def foo (x : R) := x / 2` prints `foo := fun x => x / 2` with its docstring.
context (private, will not be published): seven Section 5 units.

## Flag a numerical-parameter rule that is only finite in the paper
kind: enhancement
what: An asymptotic claim (O(N^-2)) restricted to a parameter rule the paper uses only on a finite range (j = 2..9) is vacuous on that range; the statement must extend the range. I checked this by hand. The tool could flag "O(...) claims over a finite index set" or ask the reviewer about it in the difficult cases.
why: a finite range makes an existential constant trivial, so a faithful-looking statement is vacuous.
done when: REVIEWING.md difficult cases has an entry on asymptotic bounds over finite index sets.
example: "for j = 1..5, |e_j| <= C/N_j^2" holds for some C for any sequence.
context (private, will not be published): the (5.7) clause.
