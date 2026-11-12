## Check that a witness discharges exactly the proposition's hypotheses
kind: enhancement
what: A witness is accepted when it is any theorem named in `witness`; nothing compares its type with the hypotheses of the proposition it serves. I matched, by hand, each conjunct of eighteen witnesses against the binders of the propositions (including hypotheses nested after `∃ C, ∃ N₀, ∀ N ≥ N₀`).
why: A witness that omits one hypothesis, or states a weaker variant of it, makes a vacuous proposition look inhabited; the audit trusts it silently.
done when: `check` extracts the hypothesis telescope of each proposition and reports, per witness, which hypotheses its type instantiates (by definitional match after substituting the witness's instance), with an obligation for every hypothesis not covered; or it generates the witness goal skeleton (`machinechecked witness skeleton <prop>`).
example: `def thm : Prop := ∀ x : ℝ, 0 < x → Foo x → ∃ C, ∀ n ≥ 1, ∀ u, Bar n u → Baz C n u`; a witness `⟨1, one_pos, foo_one⟩` covers `0 < x`, `Foo x` but not `∀ n ≥ 1, ∃ u, Bar n u`; the check should say "Bar not covered".
context (private, will not be published): Section 4 witnesses (Prop 4.1, Thm 4.2, Cor 4.3, Rmks 4.1, 4.3), checked by hand.

## Name the hypotheses that sit under an existential and a "for all large N"
kind: enhancement
what: The witness obligation names hypotheses of the outer telescope. Statements of the shape `∃ C > 0, ∃ N₀, ∀ N ≥ N₀, ∀ u, P N u → Q` have inner hypotheses (`P N u`) that are vacuous unless `{u | P N u}` is nonempty for all large N. These had to be found and witnessed by hand ("for every N ≥ 1, a discrete solution exists").
why: A statement can be non-vacuous in its outer hypotheses and vacuous in the inner ones (no discrete solution exists for any N), and the audit would not notice.
done when: the obligation lists inner universally quantified hypotheses under existentials and threshold quantifiers, and a witness can discharge them with a clause `∀ N ≥ 1, ∃ u, P N u` (accepted for any threshold).
example: `∃ C, ∃ N₀, ∀ N ≥ N₀, ∀ f : Fin N → ℝ, Mono f → ‖f‖ ≤ C`: obligation "for all large N: Mono (on Fin N → ℝ) inhabited".
context (private, will not be published): Prop 4.1 (IsSolution), Thm 4.2 (InSN0), Cor 4.3 (trial family).

## Record a non-degeneracy condition with a witness
kind: enhancement
what: Nothing in the inventory says what makes a witness non-degenerate; I added conjuncts (`𝔼|Y_t|² = t`, `Z = I`) to show the solution is not the zero triple, and chose a different instance for one clause. The tool cannot tell a zero-solution witness from a real one.
why: Witnesses at the zero instance are cheap and common (`X = Y = Z = 0` solves many equations) but say little about whether the statement is meaningful.
done when: a clause may carry `nondegenerate: "<Lean prop over the witness instance>"` (or the witness theorem a designated conjunct), shown in the reader beside the witness, and a warning when a witness instance consists of constants `0`.
example: `witness: "Foo.thm_hypotheses"`, `nondegenerate: "Foo.thm_hypotheses_nonzero"` proving `¬ (u =ᵐ 0)`.
context (private, will not be published): Section 4 witnesses; the earlier zero solution was degenerate.

## Number check flags journal numbers the docstring labels as such
kind: bug
what: `check` warns "cites Theorem 4.3: the paper's 4.3 is Corollary 4.3" on docstrings of the form "Theorem 4.2 of arXiv v3 (Theorem 4.3 of the journal version)", i.e. it reads the second-version number as a citation of the audited version.
why: Projects that follow the convention "give both numbers" get one false warning per statement (here dozens), which buries real misnumberings.
done when: a number qualified by a configured alternate version (e.g. `[[paper]] alternate = { name = "journal version" }`) is checked against that version's numbering, or not at all.
example: docstring "Lemma 2.1 (Lemma 3.4 of the journal version)" on a paper with no Lemma 3.4: no warning.
context (private, will not be published): every Section 4 witness and statement docstring.

## Group witness-def-review warnings by module
kind: enhancement
what: One instance module of an example (a generator, a process, a version of Brownian motion) yields a `witness-def-review` warning per definition per witness (172 here for two example modules and eighteen witnesses).
why: The list is unreadable; the reviewer needs "module X defines the instance of witnesses A..R" once.
done when: the warnings are grouped per declaring module (one finding listing the declarations and the witnesses), with a dismissal at module level.
example: `Examples/Toy.lean` defines `toyGen`, `toySol`; ten witnesses use both: one finding, not twenty.
context (private, will not be published): Examples/BrownianTerminal.lean, LinearDecay.lean.
