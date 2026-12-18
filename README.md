# Single private replacements for four-sets

**Javi Lopez · 18 December 2026** · [Article](paper.pdf) · [TeX source](paper.tex) · [Lean 4](LEAN.md) · [Verification workflow](https://github.com/Javilop/erdos-719-single-replacements/actions/workflows/verify.yml)

For a finite family of four-sets let τ be the fewest triples covering all of them by inclusion. Fix a maximum packing M of m four-sets, no two of which share a triple. A private replacement touches exactly one row of M and lies outside M.

**Theorem 1.** If every member touching a row with exactly one private replacement touches at most two rows of M, then **τ ≤ 3m + z**, where z counts rows with no private replacement. In particular, if every row has at least one, this proves τ ≤ 3m in this class.

**Theorem 2** needs the two local conditions in Section 2 instead. It permits members with more than two owners. The proof classifies conflicts between two individual choices by their induced five-cycles. One type produces a forest assignment with prescribed roots, the other leaves components on at most three positions. **Theorem 6** gives a separate criterion for k-sets in any rank k ≥ 3.

This is a partial result on [Erdős Problem 719](https://www.erdosproblems.com/719). Section 15 gives the sufficient conditions for the decomposition bound. The proof uses the earlier [two-replacement theorem and option calculus](https://github.com/Javilop/erdos-719-two-replacements/tree/01b4d012cbb1bac2886cdc617f5d31caaa56d991) and removes the surcharge for all single rows under the stated assumptions.

## Reproduction

```sh
python3 -B checks/verify.py
```

[Algorithm](checks/construct.py) · [Verification guide](checks/README.md) · [Expected output](checks/counts.txt) · [File hashes](SHA256SUMS)

Python 3.10 or later suffices. The construction takes a maximum packing as an input hypothesis. It checks the budget and verifies the returned cover directly. The [Lean 4 supplement](LEAN.md) proves Lemma 3, Theorem 6 in every rank and its conditional decomposition result. The proofs of Theorems 1 and 2 are in the article. Python tests the construction and selected steps on finite instances.

## Credits and licensing

Javi Lopez directed the investigation with extensive assistance from OpenAI Codex for mathematics, searches, programming, tests and preparation and revision of the text. See [sources](THIRD-PARTY-NOTICES.md), [citation](CITATION.cff), [MIT for code](LICENSE) and [CC BY 4.0 for text and data](LICENSE-DATA).
