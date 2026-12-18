"""Direct checks of the hypotheses, the budget and the returned faces."""
from collections import Counter
from itertools import combinations, product
from random import Random
from construct import check, cover, joint, key, match_roots, only


def hit(a, b):
    return sum(x in b for x in a) >= 3


def larger(f, r):
    # Include/exclude search on the actual family.
    def go(rows, left):
        while len(rows) >= left:
            if left == 1:
                return True
            first, *rows = rows
            if go([t for t in rows if not hit(first, t)], left-1):
                return True
        return False

    return go(sorted(f, key=key), r+1)


def direct(f, m, stats):
    # Determine applicability independently.
    p = {}
    singles = {}
    for u in m:
        p[u] = [t for t in f-m if hit(t, u)
                and all(not hit(t, v) for v in m-{u})]
        if len(p[u]) == 1:
            v = p[u][0]
            singles[u] = v
            if all(frozenset(a) in f for a in combinations(u | v, 4)):
                return False
    for t in f-m:
        own = {v for v in m if hit(t, v)}
        if len(own) <= 2 or any(not p[u] for u in own):
            continue
        s = own & singles.keys()
        if len(s) >= 2 and not any(hit(t, singles[u]) for u in s):
            return False
    c = cover(f, m, stats)
    empty = sum(not p[u] for u in m)
    check(len(c) <= 3*len(m)+empty, "independent budget")
    check(all(len(x) == 3 for x in c), "cardinality of face")
    check(all(any(x <= t for x in c) for t in f), "direct inclusion")
    return True


def six(stats):
    ground = frozenset(range(6))
    rows = {ground - set(a) for a in combinations(ground, 2)}
    for m in range(1, 4):
        pack = {ground - {2*i, 2*i+1} for i in range(m)}
        big = [set(a) for a in combinations(rows, m+1)
               if all(not hit(u, v) for u, v in combinations(a, 2))]
        legal = tested = 0
        extra = sorted((t for t in rows - pack if any(hit(t, u) for u in pack)), key=key)
        for mask in range(1 << len(extra)):
            f = pack | {t for i, t in enumerate(extra) if (mask >> i) & 1}
            if any(q <= f for q in big):
                continue
            legal += 1
            tested += direct(f, pack, stats)
        print("six points, packing", m, "maximum", legal, "applicable", tested)


def sample(stats):
    rng = Random(719)
    tested = legal = 0
    for n in range(7, 13):
        rows = [frozenset(x) for x in combinations(range(n), 4)]
        for _ in range(600):
            f = set(rng.sample(rows, 5+rng.randrange(11)))
            m = set()
            for u in sorted(f, key=key):
                if all(not hit(u, t) for t in m):
                    m.add(u)
            if not larger(f, len(m)):
                legal += 1
                tested += direct(f, m, stats)
    print("sample, maximum", legal, "applicable", tested)


def growing(stats):
    # Local extensions use the two coordinate patterns in the article.
    # This is sampling. Check size of the packing separately each time.
    rng = Random(19719)
    tested = bad = 0
    for _ in range(1800):
        ground = frozenset(range(13))
        base = frozenset((0, 1, 2))
        up = [(base | {3}, base | {4})]
        ts = []
        goal = 3 + rng.randrange(4)
        for _attempt in range(60):
            if len(up) == goal:
                break
            u,p = rng.choice(up)
            a,b,h = rng.sample(sorted(u & p), 3)
            y,z = rng.sample(sorted(ground-(u|p)), 2)
            d,e = only(u-p), only(p-u)
            if rng.randrange(2):
                v = frozenset((d,e,h,z))
                t = (u-{b}) | {z}
                q = (v-{d}) | {b}
            else:
                v = frozenset((a,h,y,z))
                t = (u-{b}) | {y}
                q = (v-{y}) | {e}
            if any(hit(v,w) or hit(w,q) or hit(v,r) or (u!=w and hit(t,w))
                   for w,r in up) or any(hit(v,s) for s in ts):
                continue
            up.append((v,q))
            ts.append(t)
        m = {u for u,p in up}
        f = m | set(ts) | {p for u,p in up}
        for u,p in up:
            for a in sorted(u & p):
                t = (u | p) - {a}
                if rng.randrange(5)==0 and any(hit(t,v) for v in m-{u}):
                    f.add(t)
        if larger(f,len(m)):
            bad += 1
        else:
            tested += direct(f,m,stats)
    print("grown families, augmentable", bad, "applicable", tested)


def examples(stats):
    # The cube on triples requires eight distinct choices of roots.
    # This tests the forest algorithm on its own hypotheses.
    from construct import orient_b
    H = [frozenset(2*i+e for i, e in enumerate(bits)) for bits in product(range(2), repeat=3)]
    d = [7+sum(a)%2 for a in H]
    arcs = {(i, j): (a & b) | {d[i], d[j]} for (i, a), (j, b) in
            combinations(enumerate(H), 2) if len(a & b) == 2}
    from collections import defaultdict
    ans = defaultdict(list)
    orient_b(arcs, H, [6]*8, ans, stats)
    check(sum(map(len, ans.values())) == 12, "cube assignment")
    check(set(match_roots({0: {0, 1}, 1: {0}}).values()) == {0, 1}, "reroute")
    # Two positions with both extras. Check all internal members and
    # the proposed demands directly, without any appeal to maximality.
    c = frozenset((0, 1, 2))
    for k in (2, 3):
        U = [(c-{i}) | {3, 4+i} for i in range(k)]
        P = [c | {4+i} for i in range(k)]
        tree = {i: {j for j in range(k) if abs(j-i)==1} for i in range(k)}
        ts = {frozenset((3, 4+i, 5+i, 2-2*i)) for i in range(k-1)}
        internals = {t for i in range(k) for t in [(U[i] | P[i])-{b} for b in U[i]&P[i]]}
        for extra in product(*[[None]+sorted(tree[i]) for i in range(k)]):
            assign = defaultdict(list)
            for i, a in enumerate(extra):
                if len(tree[i]) == 1:
                    assign[i].append((c-{i}) | {3, 7+i})
                if a is not None:
                    w = 7+i if len(tree[i]) == 1 else 4+next(iter(tree[i]-{a}))
                    assign[i].append((U[i]-{a}) | {w})
            pay = joint(tree, U, P, list(range(k)), assign, stats)
            needs = ts | internals | {t for x in assign.values() for t in x}
            check(all(any(a <= t for a in pay) for t in needs)
                  and all(len(a)==3 for a in pay), "joint construction")
    print("joint patterns", 4+12)


if __name__ == "__main__":
    summary = Counter()
    six(summary)
    sample(summary)
    growing(summary)
    print("families", sorted(summary.items()))
    unit = Counter()
    examples(unit)
    print("units", sorted(unit.items()))
