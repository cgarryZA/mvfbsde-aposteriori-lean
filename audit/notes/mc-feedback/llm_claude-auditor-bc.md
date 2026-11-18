## Definition units list only the passage of the claim that uses them, not the passage that defines the object
kind: enhancement
what: For a definition whose object is printed in a paragraph other than the claim that uses it (e.g. a sampling rule printed as equation (7) and used by a claim at equation (5)), `review read` gives only the using claim's passage ("No passage is recorded as defining it"). The reviewer has to locate the defining text in the source by hand; `--context` shows only 12 lines around the using passage.
why: The reviewer's reading must be of the object's own definition. Without its passage, the review cannot record which printed text the definition was compared against, and two reviewers may read different paragraphs.
done when: `review read` for a definition unit offers the paper's passages that define the object (by label or nearby display that introduces the symbol), or says plainly that the inventory has no defining passage and suggests candidate passages by label.
example: Synthetic paper: "(7) N = [2^j]" defined in Section 5; claim "eq:err (5)" uses N. Unit def:Toy.ruleN shows only (5).
context (private, will not be published): Section 5.1 definitions (rules, sample law, scheme output) all showed only the passage of the error-identity claim.

## Show output repeats each shared definition in full for every unit
kind: enhancement
what: `review show UNIT` prints the full body of every definition below the unit, including large ones already shown for sibling units in the same session (`--definitions --fold` exists but is not the default for plain `show`). With ten related units, the same helper definitions were printed ten times.
why: Batch reviewers spend most of their reading on repeated text and risk missing the one definition that differs.
done when: plain `review show` folds definitions already shown to this reviewer (with a flag to expand), or `review show --with UNIT2` shows several locked units together with shared definitions once.
example: Units def:Toy.errA and def:Toy.errB both use def Toy.meanSq; the second `show` prints meanSq in full again.
context (private, will not be published): reviewing ten Section 5.1 definitions that share the scheme helpers.
