# Inventory brief: every claim of one part of the paper (arXiv v3)

You are building the claim inventory of the part of the paper named in your prompt (a range of
lines of the arXiv v3 LaTeX file). The inventory is the list of everything that part asserts or
defines, so that each item can later be stated in Lean, reviewed against the paper, and proved,
or be recorded with a reason as not formal. It is the foundation of the whole audit: a claim
missing from it is a claim nobody checks.

Read `tools/orchestration/briefs/COMMON.md` first. Read your part of the paper completely and carefully,
including the notation it relies on from earlier parts (the Introduction's notation paragraph,
around lines 700–835, defines the time grid, the index sets, the spaces of processes, the
conditional expectation `E_i` and the increment notation; read it whichever part is yours).

## What counts as an entry

One entry for each of:

- every numbered statement (theorem, proposition, lemma, corollary, definition, assumption,
  remark), using the ids MachineChecked found where it found the statement;
- every standing setting or piece of notation that statements depend on (the probability space,
  the filtration, the grid, the driving martingale and its conditional covariance condition, the
  spaces of processes, the scheme's equations, the estimator's formula, the family of equations
  indexed by λ, and so on): kind `setting` or `notation`, scope `definition`;
- every claim made in running text outside a numbered statement ("it is clear that…", "one can
  show…", a sentence asserting an equivalence, a consequence, or a property of an object), each
  as its own entry;
- every displayed, labelled equation that is itself a claim and is used later;
- inside each proof: the proof's main steps (inequalities or identities the proof asserts on the
  way), as `proof-step` entries attached to the result they prove (`parent`). Take the steps a
  reader would need to check to believe the proof, at the granularity of the paper's own
  displays; a long proof may have 10–30.

## Scope: what kind of thing each entry is

- `formal`: a mathematical claim to be stated and proved in Lean as printed.
- `definition`: it defines or fixes an object or notation.
- `proof-step`: a step inside a proof (it gets its own verdict later: holds as printed, or not).
- `literature`: a result the paper cites from elsewhere without proof (say which, and whether
  the paper's own results depend on it).
- `empirical`: a statement about numerical experiments or observed behaviour.
- `expository`: motivation, history, description with no checkable mathematical content.
- `part-of`: its content is wholly carried by another entry (name it).
- `duplicate`: restates another entry (name it).

When in doubt between `formal` and something weaker, choose `formal` and say why you doubted.

## Output

Write `audit/notes/<PART>.json` (PART is given in your prompt): a JSON list of entries in
paper order, each

```json
{
 "key": "thm:stab_exp",
 "mc_id": "P:thm:stab_exp",
 "kind": "proposition",
 "number": "Proposition 2.1",
 "title": "Stability of the λ-family under perturbations",
 "lines": [1203, 1280],
 "context": [{"lines": [1143, 1164], "why": "the λ-family of equations it refers to"}],
 "scope": "formal",
 "scope_reason": "",
 "parent": null,
 "statement": "<the claim restated in your own words with every quantifier explicit and in order: what is fixed first, what each constant may depend on, which objects are assumed to exist and which are asserted to exist, the exact hypotheses, the exact conclusion>",
 "uses": ["assum:fbsde_discrete_exp", "def:MV-fbsde", "eq:MV-fbsde_exp_lambda"],
 "ambiguities": ["<each place where the text admits two readings, with both readings>"],
 "suspect": ["<each place where the claim as printed looks false, needs an unstated hypothesis, or has a typo that changes meaning; give the reason, and a counterexample if you have one>"],
 "proof": {"lines": [4199, 5206], "uses": ["lemma:gronwall"], "outline": "<5-15 lines: the argument's skeleton in your own words>", "needs": ["<mathematical tools the proof uses: tower property, conditional Cauchy–Schwarz, discrete Grönwall, Banach fixed point, …>"], "gaps": ["<steps you could not verify from what is written, with line numbers>"]}
}
```

- `key`: the LaTeX label when the item has one; otherwise a slug of the form
  `sec2:driving-martingale`. Keys are unique within the paper.
- `mc_id`: the id from `$S/rsz/check-zero.json` if MachineChecked found this statement, else
  null.
- `lines`: the item's own lines; `context`: other passages needed to read it.
- `proof`: null when the item has no proof in the paper (then say in `scope_reason` or
  `statement` whether a proof is given elsewhere, cited, or absent).
- For a `proof-step`: `parent` is the key of the result, `statement` is the step as printed in
  your own words, and `suspect` matters most: check each step's algebra and its use of earlier
  results honestly.

Also write `audit/notes/<PART>.md`: a readable digest of at most 250 lines for the
orchestrator: (1) a table of the entries (key, number, kind, scope, one-line statement);
(2) **Modelling notes**: the objects a Lean formalisation of this part must define, with the
exact printed definition of each and every choice a formaliser would have to make that the paper
leaves open; (3) **Dependency order**: which results use which, as a list of edges; (4) **Risks**:
the `suspect` and `ambiguities` items that matter most, and the proofs that look hardest to
formalise, with why.

Compare your numbered statements with `$S/rsz/check-zero.json`: if MachineChecked missed a
numbered statement, mis-numbered one, or listed something that is not a statement, record it in
your MachineChecked feedback file.

Accuracy matters more than speed. Do not skim proofs: the proof-step entries and the `suspect`
lists are the main value of this pass.
