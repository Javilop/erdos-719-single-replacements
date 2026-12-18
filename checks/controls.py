"""Negative controls on preconditions, orientation and joint accounts."""
from collections import defaultdict, Counter
from construct import check, cover, joint, match_roots, orient_b


def rows(spec):
    return [frozenset(map(int, row)) for row in spec.split()]


def reject(msg, op, *args):
    try:
        op(*args)
    except ValueError as exc:
        check(str(exc) == msg, "unexpected rejection: " + str(exc))
        return 1
    raise AssertionError("incorrectly accepted: " + msg)


def main():
    n = 0
    n += reject("uniformity", cover, rows("012"), [])
    n += reject("packing outside family", cover, rows("0123"), rows("4567"))
    n += reject("packing", cover, rows("0123 0124"), rows("0123 0124"))
    n += reject("packing not maximal", cover, rows("0123 4567"), rows("0123"))
    n += reject("incompatible private pair", cover, rows("0123 0124 0135"), rows("0123"))
    n += reject("three internals", cover,
                rows("0123 0124 0345 1346 0134 0234 1234"), rows("0123 0345 1346"))
    n += reject("third owner", cover,
                rows("0123 1234 0235 0136 1247 0258 0169"), rows("1234 0235 0136"))
    n += reject("augmenting pair", cover, rows("0123 1234 0235 1247 0258"), rows("1234 0235"))
    n += reject("no distinct roots", match_roots, {1:{0},2:{0}})
    n += reject("invalid tree", orient_b,
                dict(zip([(0,1),(0,2),(1,2)],rows("0145 0246 0356"))),
                rows("012 013 023"), [7]*3, defaultdict(list), Counter())
    n += reject("expected short path", joint, {0:{1,2},1:{0,2},2:{0,1}},
                [],[],[],{},Counter())
    n += reject("bad residual labels", joint, {0:{1},1:{0}}, rows("1234 0235"),
                rows("0124 0125"),[0,0],{},Counter())
    print("negative controls rejected", n)


if __name__ == "__main__":
    main()
