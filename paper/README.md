# The paper

C. Reisinger, W. Stockinger and Y. Zhang, *A posteriori error estimates for fully coupled
McKean–Vlasov forward-backward SDEs*, IMA Journal of Numerical Analysis 44 (2024), 2323–2369,
[doi:10.1093/imanum/drad060](https://doi.org/10.1093/imanum/drad060);
[arXiv:2007.07731](https://arxiv.org/abs/2007.07731) (v3, 7 June 2023, the revised version).

The journal version is arXiv v3 after copy-editing. A comparison of the two, statement by
statement and display by display, found the same mathematics in both, apart from typesetting:
the stability estimate of Proposition 2.1 (journal: 2.4) has a parenthesis left open in arXiv v3
and closed after the wrong term in the journal, and the journal has a few stray characters.

## Rights, and what may be in this repository

The paper is not ours and neither version may be redistributed:

- the journal version is "© The Author(s) 2023. Published by Oxford University Press on behalf
  of the Institute of Mathematics and its Applications. All rights reserved." It is not open
  access;
- the arXiv version is under arXiv's non-exclusive licence to distribute, which lets arXiv
  distribute it and gives nobody else that right.

So:

- **`paper/private/`** holds a copy of the journal PDF for reference **while this repository is
  private**. It must not be there when the repository is public, and it must not be in the
  history either: making a repository public publishes every commit. CI's `paper-guard` job
  (`tools/check_paper_guard.sh`) fails when the repository is public and a copy is tracked, is
  not ignored, or is reachable from any branch or tag (by path, or by the blob ids listed in
  `paper/private-blobs.txt`). The job also runs when the repository is made public and once a
  day. It reports a problem; it cannot undo a publication. Before making the repository public,
  follow the three steps the script prints.
- **The source MachineChecked reads** is the arXiv source of v3, which MachineChecked downloads
  itself (`source = { arxiv = "2007.07731v3" }` in `machinechecked.toml`) into `.machinechecked/`
  (ignored by Git). Nothing of it is committed. The inventory pins each claim's passage by a
  SHA-256 of its text, so a different source fails the check.
- **The reader MachineChecked writes** (`machinechecked build`, `MachineChecked.html`,
  `.machinechecked/`) contains the paper. Keep it private: do not publish it or upload it as an
  artifact of a public repository.
- Lean docstrings and reviews state the mathematics in their own words and cite the paper by
  statement number. They do not reproduce passages of it.

This is a reading of the two licence statements, not legal advice.

## Statement numbers

MachineChecked reads arXiv v3, so **statement numbers in this repository are those of arXiv
v3**, on both branches. The journal numbers every statement of a section in one sequence, so
some differ. The map below has been checked against both texts. Equation numbers are the same
in both versions. "Proposition 2.4" names a different statement in each, so a reference to it
must say which version it means.

| arXiv v3 | Journal |
|---|---|
| Remark 2.1 | Remark 2.1 |
| (H.1) | (H.1) |
| Remark 2.2 | Remark 2.2 |
| Definition 2.1 | Definition 2.3 |
| Proposition 2.1 | Proposition 2.4 |
| Corollary 2.2 | Corollary 2.5 |
| Lemma 2.3 | Lemma 2.6 |
| Proposition 2.4 | Proposition 2.7 |
| Theorem 2.5 | Theorem 2.8 |
| Theorem 3.1 | Theorem 3.1 |
| Theorem 3.2 | Theorem 3.2 |
| Remark 3.1 | Remark 3.3 |
| (H.2) | (H.2) |
| Remark 4.1 | Remark 4.1 |
| Proposition 4.1 | Proposition 4.2 |
| Theorem 4.2 | Theorem 4.3 |
| Remark 4.2 | Remark 4.4 |
| Corollary 4.3 | Corollary 4.5 |
| Remark 4.3 | Remark 4.6 |
| Lemmas A.1–A.3 | Lemmas A.1–A.3 |

MachineChecked shows (H.1) and (H.2) as "Assumption 1" and "Assumption 2".
