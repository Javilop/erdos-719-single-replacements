# Single private replacements in Lean 4

[Paper](paper.pdf) · [Theorem 6](formal/OneTheorem.lean) · [Workflow](https://github.com/Javilop/erdos-719-single-replacements/actions/workflows/verify.yml)

## Scope

This supplement proves Lemma 3 and Theorem 6, including the conditional Erdős–Sauer consequence of Theorem 6. Theorems 1 and 2, which treat additional families of four-sets using joint payments along paths, have written proofs in the paper. Their finite tests are described in [checks](checks/README.md).

The theorems use the namespace `Sauer.Exchanges.Triples`. The point type need not be finite. All families in the packing and covering arguments are finite. A row is poor if it has at most one private replacement.

| Part | Formal reference |
| --- | --- |
| Select compatible replacements from menus with one exceptional row | [simultaneous4](formal/OneSelection.lean) |
| Lemma 3, with isolated options removed from the count of four | [mixed4](formal/OneMixed.lean) |
| Payment for a row with one private replacement and a chosen pair | [save_pair](formal/OnePair.lean) |
| Theorem 6 for arbitrary k ≥ 3 and an arbitrary admissible selection | [single_replacements](formal/OneTheorem.lean) |
| Selecting all poor rows and applying the result to simplices | [all_selected and erdos_719_single](formal/OneBridge.lean) |

Write `r = k − 1`. For a maximum packing M and a selection S, the proof gives a cover C with

`C.card + S.card ≤ r * M.card + (poor M F).card`.

Each selected row has exactly one private replacement and a designated pair in the common face. No outside member may be exposed at two selected rows. Each exposed member has at most four owners after the isolated choices have been removed. The theorem quantifies over all outside members and uses the original packing for the test of privacy.

The specialization `erdos_719_single` requires a maximum packing of the simplex family for which every poor row can be selected at once. The workflow compares the five upstream definitions and the problem statement after accounting for this additional hypothesis. The unrestricted statement of #719 is outside the scope of this result.

## Reproduce from a clean checkout

Use Lean and Mathlib v4.33.1 on a system with Git, curl, Python 3 and the Lean toolchain. The workflow installs Lean on Ubuntu using the pinned helper in `ci`. The unmodified paper and the Python examples have their own job.

```bash
sha256sum --check SHA256SUMS
python3 -B ci/upstream.py --upstream
python3 -B ci/fetch.py
cd formal
lake exe cache get $(cat MathlibModules.txt)
lake build --wfail
lake env lean -DwarningAsError=true Audit.lean > ../axioms.txt
python3 -B ../ci/upstream.py --axioms ../axioms.txt
lake env leanchecker --fresh -v Audit
cd ..
python3 -B ci/negative-lean.py
```

The dependency fetch is for a clean directory. It checks out the precise revisions in the manifest. The release includes 56 local Lean files counting the audit module. The axiom check reads 184 reports and permits only `propext`, `Classical.choice` and `Quot.sound`. The fresh kernel replay is a separate step. The negative controls first recompile twelve unchanged copies of declarations, then change one premise or conclusion per copy. A proof error is required in each changed copy. Those tests measure sensitivity of these proofs to the edits. They do not decide whether the altered claims are true.
