# Running the checks

From the repository root, run `python3 -B checks/verify.py`. The construction uses only the Python standard library. The test runner compares the output to [counts.txt](counts.txt) and repeats the negative controls with two explicit hash seeds.

- [construct.py](construct.py) implements the proof of Theorem 2. Call `cover(family, packing)` with collections of four-sets of integers. It returns a set of triples as frozensets. The hypotheses include maximum packing size. Its input checks do not certify maximum size.
- [geometry.py](geometry.py) checks eligible families on six points with a fixed normalized packing and two deterministic samples on larger ground sets. A separate include/exclude search checks maximum size for the samples. Of the 1,800 grown examples, 1,401 had larger packings and three more failed the hypotheses. The cube tests the choice of distinct roots. The sixteen local templates test the joint payment table, including combinations of requests supplied directly to the routine. These unit tests do not require that every template arise in a maximum packing.
- [choices.py](choices.py) constructs five-cycles from the actual sets. It fixes a central A or B edge on six or seven points and extends its ends with up to two and four additional labels respectively. Intersections and packing size are checked directly. The selection test enumerates options on five labels, with four owners. Each of the 12 possible exceptional options is paired with all 24 choices of a two-option menu at each other owner.
- [controls.py](controls.py) checks for rejections of deliberately malformed inputs and violations of the local rules.

An example with two single rows can be run from this directory.

```python
from construct import cover

family = [[1,2,3,4], [0,1,2,4], [0,2,3,5], [0,1,2,5], [2,3,4,5]]
packing = [family[0], family[2]]
triples = cover(family, packing)
assert len(triples) <= 6
assert all(any(s.issubset(t) for s in triples) for t in family)
```
