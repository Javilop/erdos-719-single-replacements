"""Generate concrete induced five-cycles and paths of them from set intersections."""
from collections import Counter
from itertools import combinations, product
from construct import check, only
from geometry import direct, hit, larger


def neighbors(u, ground):
    for x in sorted(u):
        for y in sorted(ground-u):
            yield (u - {x}) | {y}


def incident(u, p, ground):
    # Enumerate (V,Q,T) from scratch: U-T-V-Q-P-U.
    for t in neighbors(u, ground):
        if hit(p, t):
            continue
        for v in neighbors(t, ground):
            if hit(v, u) or hit(v, p):
                continue
            for q in neighbors(v, ground):
                if not hit(p, q) or hit(q, u) or hit(q, t):
                    continue
                yield v, q, t


def profile(u, p, v, q, t):
    b, w, a, z = only(u-t), only(t-u), only(p-q), only(q-p)
    check(b in u & p and a in u & p and not {w,z} & (u|p), "domain")
    e, d = only(p-u), only(u-p)
    if a == b:
        check(w != z and v == ((u - {b,d}) | {w,z})
              and v - q == {w} and q - v == {e}, "B coordinates")
        return "B"
    h = only((u & p)-{a,b})
    check(w == z and v == {d,h,e,w} and v - q == {d}
          and q - v == {b}, "A coordinates")
    return "A"


def audit_edge():
    u, p = frozenset((0,1,2,3)), frozenset((0,1,2,4))
    found = {}
    counts = Counter()
    for v, q, t in incident(u, p, frozenset(range(7))):
        check((v, q) not in found, "second demand")
        found[v, q] = t
        counts[profile(u, p, v, q, t)] += 1
        check(not larger({u, p, v, q, t}, 2), "C5 size")
    print("five-cycles through fixed edge on seven points", sorted(counts.items()))


def audit_paths(stats):
    # Fix one centre edge of type A or B and test all two-sided
    # continuations on the specified ground sets.
    counts = Counter()
    for kind in ("A", "B"):
        if kind == "A":
            a, p, b, q, t = map(frozenset, [
                [1,2,3,4], [0,1,2,4], [0,2,3,5], [0,1,2,5], [2,3,4,5]])
            base = 6
        else:
            a, p, b, q, t = map(frozenset, [
                [0,1,2,3], [0,1,2,4], [0,1,5,6], [0,1,4,6], [0,1,3,5]])
            base = 7
        check(profile(a,p,b,q,t) == kind, "centre")
        def extensions(u, r, v, s, n):
            for w, y, l in incident(u, r, frozenset(range(n))):
                if any(hit(w,o) for o in (v,s,t)) or hit(v,y) or hit(v,l):
                    continue
                if hit(t,l):
                    continue
                check(not hit(y,t) and not hit(s,l), "remote private")
                if not hit(y,s):
                    check(larger({u,r,v,s,w,y,l,t}, 3), "missing 4 for 3")
                    continue
                yield w,y,l

        left = list(extensions(a,p,b,q,base+2))
        right = list(extensions(b,q,a,p,base+4))
        for (u,r,l), (v,s,h) in product(left,right):
            if any(hit(x,y) for x,y in ((u,v),(u,s),(u,h),(v,r),(v,l))):
                continue
            f, m = {a,p,b,q,u,v,r,s,t,l,h}, {a,b,u,v}
            counts[kind+" paths"] += 1
            if larger(f,4):
                counts[kind+" augmentable"] += 1
                continue
            if kind == "A":
                check(p & q <= r and p & q <= s, "mixed continuation")
            check(direct(f,m,stats), "path ineligible")
            counts[kind+" tested"] += 1
    print("three-edge paths, labelled sample", sorted(counts.items()))


def audit_menus():
    # A fixed owner with one option and three owners with two.
    def menus(i):
        possible = [(i,j,k) for j in range(5) for k in range(5)
                    if len({i,j,k}) == 3]
        if i == 0:
            return [(x,) for x in possible]
        return [(x,y) for x,y in combinations(possible,2)
                if x[1] == y[1] or x[2] == y[2]]
    def good(picks):
        for j,k,h in picks:
            if (k,j,h) in picks or (h,k,j) in picks:
                return False
        return True
    count = 0
    for m in product(*(menus(i) for i in range(4))):
        check(any(good(p) for p in product(*m)), "four-owner table")
        count += 1
    print("four-owner option tables on five symbols", count)


if __name__ == "__main__":
    audit_edge()
    counts = Counter()
    audit_paths(counts)
    print("path calls", sorted(counts.items()))
    audit_menus()
