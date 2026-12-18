"""Construct a face cover as in Theorem 1 of the accompanying article.

Input: iterables of distinct four-sets of integers and a maximum packing.
Maximality by size is a hypothesis, not a result of this procedure.
All output faces, the budget and the cover are checked by inclusion.
"""
from collections import Counter, defaultdict, deque
from itertools import combinations


def check(ok, reason):
    if not ok:
        raise ValueError(reason)


def key(a):
    return tuple(sorted(a))


def only(a):
    check(len(a) == 1, "expected one point")
    return next(iter(a))


def meet(a, b):
    return len(a & b) >= 3


def faces(row):
    return {row - {x} for x in row}


def pair_pay(rows):
    a = sorted(rows, key=key)
    pay = {s & t for s, t in zip(a[::2], a[1::2])}
    if len(a) % 2:
        pay.add(a[-1] - {min(a[-1])})
    return pay


def rich(u, alts, private, m):
    """The even-rank price in Two private replacements, specialized to four."""
    holes = {only(u - p) for p in alts}
    tips = {only(p - u) for p in alts}
    if len(holes) >= 2:
        z = u | {only(tips)}
        if len(holes) == 2:
            return {u - {b} for b in holes} | {(z - (u - holes))}
        return pair_pay(z - {a} for a in z)
    d = only(holes)
    h = u - {d}
    if len(tips) >= 3:
        return {h}
    bad = set()
    for b, c in combinations(sorted(h), 2):
        v = (u - {b, c}) | tips
        if v in m:
            bad.update(a for a in (b, c) if (v - {d}) | {a} in private[v])
    check(h - bad, "no safe omission at a rich row")
    return faces(u) - {u - {min(h - bad)}}


def components(edges):
    """Components, with an edge identified by its two distinct endpoints."""
    graph = defaultdict(set)
    for i, j in edges:
        graph[i].add(j)
        graph[j].add(i)
    unseen = set(graph)
    while unseen:
        start = min(unseen)
        unseen.remove(start)
        q = [start]
        tree = {}
        for u in q:
            tree[u] = graph[u]
            new = sorted(graph[u] & unseen)
            unseen.difference_update(new)
            q.extend(new)
        yield tree


def match_roots(wants):
    """Alternating paths for a system of distinct representatives."""
    used = {}
    for start in sorted(wants):
        visit = {start}
        via = {}
        q = deque([start])
        target = None
        while q and target is None:
            v = q.popleft()
            for group in sorted(wants[v]):
                if group in via:
                    continue
                via[group] = v
                if group not in used:
                    target = group
                    break
                x = used[group]
                if x not in visit:
                    visit.add(x)
                    q.append(x)
        check(target is not None, "no distinct roots")
        inv = {v: g for g, v in used.items()}
        while True:
            x = via[target]
            used[target] = x
            if x == start:
                break
            target = inv[x]
    check(set(used.values()) == set(wants), "missing root")
    return used


def orient_b(arcs, H, e, assigned, stats):
    """Assign the edges of type B by peeling and rooted trees."""
    rest = dict(arcs)
    while rest:
        inc = defaultdict(list)
        for edge, t in sorted(rest.items()):
            for i in edge:
                inc[i].append((edge, t))
        found = False
        for i in sorted(inc):
            if len({only(H[i] - t) for edge, t in inc[i]}) == 1:
                for edge, t in inc[i]:
                    assigned[i].append(t)
                    del rest[edge]
                stats["peel B"] += 1
                found = True
                break
        if not found:
            break

    groups = defaultdict(list)
    for i, j in rest:
        a = H[i] | H[j]
        check(e[i] == e[j] and len(a) == 4, "bad B label")
        groups[e[i], key(a)].append((i, j))
    trees = []
    at = defaultdict(set)
    for group in sorted(groups):
        for tree in components(groups[group]):
            check(len(tree) <= 4 and sum(map(len, tree.values())) == 2*(len(tree)-1),
                  "invalid tree")
            for v in tree:
                at[v].add(len(trees))
            trees.append(tree)
            stats[f"tree size {len(tree)}"] += 1
    check(all(len(x) <= 3 for x in at.values()), "too many groups")
    wants = {i: x for i, x in at.items() if len(x) == 3}
    check(all(len(trees[g][i]) == 1 for i in wants for g in wants[i]),
          "expected leaves")
    roots = match_roots(wants)
    stats["prescribed roots"] += len(roots)
    for g, tree in enumerate(trees):
        root = roots.get(g, min(tree))
        seen = {root}
        q = [root]
        for i in q:
            for j in sorted(tree[i] - seen):
                seen.add(j)
                q.append(j)
                assigned[j].append(rest[tuple(sorted((i, j)))])
        check(seen == set(tree), "tree disconnected")
    for ts in assigned.values():
        check(len(ts) < 2 or len(set.intersection(*map(set, ts))) == 3,
              "B assignment lacks a face")


def peel_a(edges, assigned, stats):
    rest = dict(edges)
    while True:
        inc = defaultdict(list)
        for edge, t in rest.items():
            for i in edge:
                inc[i].append(t)
        chosen = next(((edge, i) for edge, t in sorted(rest.items()) for i in edge
                       if all(meet(t, s) for s in assigned[i] + inc[i])), None)
        if chosen is None:
            return rest
        edge, i = chosen
        assigned[i].append(rest.pop(edge))
        stats["peel A"] += 1


def joint(tree, U, P, e, assigned, stats):
    """Cover internals, incident assignments, and unpaid edges in one path."""
    check(len(tree) in (2, 3) and sum(map(len, tree.values())) == 2*len(tree)-2,
          "expected short path")
    c = frozenset.intersection(*(P[i] for i in tree))
    d = only({only(U[i] - P[i]) for i in tree})
    check(len(c) == 3 and {e[i] for i in tree} <= c
          and len({e[i] for i in tree}) == len(tree), "bad residual labels")
    conflict = {}
    ordinary = {}
    for i in tree:
        z = only(P[i] - c)
        normal = [t for t in assigned[i] if z not in t]
        other = [t for t in assigned[i] if z in t]
        check(len(other) <= 1, "too many extras")
        ordinary[i] = normal
        if other:
            j = only({j for j in tree[i] if e[j] not in other[0]})
            conflict[i] = j
    stats[f"path size {len(tree)}"] += 1
    stats[f"extras {len(tree)}/{len(conflict)}"] += 1
    pay = {(c - {x}) | {d} for x in c}
    if len(tree) == len(conflict) == 2:
        i, j = sorted(tree)
        check(len(assigned[i]) == 2 and len(ordinary[i]) == 1, "bad double extra")
        pay.remove((c - {e[i]}) | {d})
        pay.add(U[j] - {e[i]})
        pay.add(assigned[i][0] & assigned[i][1])
    else:
        for i in tree:
            for j in tree[i]:
                if conflict.get(i) == j or (i < j and conflict.get(j) != i):
                    pay.add(U[i] - {e[j]})
    check(len(pay) <= 2 * len(tree), "joint budget exceeded")
    return pay


def cover(family, packing, stats=None):
    """Return a set of triples. The hypotheses are stated in the paper."""
    if stats is None:
        stats = Counter()
    f = set(map(frozenset, family))
    m = set(map(frozenset, packing))
    check(m <= f, "packing outside family")
    check(all(len(s) == 4 for s in f), "uniformity")
    check(all(not meet(s, t) for s, t in combinations(m, 2)), "packing")
    owners = {t: {u for u in m if meet(t, u)} for t in sorted(f - m, key=key)}
    check(all(owners.values()), "packing not maximal")
    private = defaultdict(set)
    for t, rows in owners.items():
        if len(rows) == 1:
            private[only(rows)].add(t)
    empty = {u for u in m if not private[u]}
    pay = set()
    for u in m:
        if u in empty:
            pay |= faces(u)
        elif len(private[u]) >= 2:
            check(all(meet(s, t) for s, t in combinations(private[u], 2)),
                  "incompatible private pair")
            pay |= rich(u, private[u], private, m)

    U = sorted((u for u in m if len(private[u]) == 1), key=key)
    P = [only(private[u]) for u in U]
    H = [u & p for u, p in zip(U, P)]
    e = [only(p - u) for u, p in zip(U, P)]
    pay.update(H)
    internal = []
    for h, u, p in zip(H, U, P):
        spans = {(u | p) - {b} for b in h} & f
        check(len(spans) <= 2, "three internals")
        internal.append(spans)
    idx = {u: i for i, u in enumerate(U)}
    a_edges = {}
    b_edges = {}
    for t, rows in owners.items():
        if empty & rows:
            continue
        singles = sorted(idx[u] for u in rows if u in idx)
        if any(meet(P[i], t) for i in singles) or len(singles) < 2:
            continue
        check(len(rows) == 2, "third owner")
        i, j = singles
        check(meet(P[i], P[j]), "augmenting pair")
        check((i, j) not in a_edges and (i, j) not in b_edges, "repeated pair")
        store = b_edges if e[i] == e[j] else a_edges
        store[i, j] = t
    stats["edges A"] += len(a_edges)
    stats["edges B"] += len(b_edges)
    assigned = defaultdict(list)
    orient_b(b_edges, H, e, assigned, stats)
    rest = peel_a(a_edges, assigned, stats)
    unused = set(range(len(U)))
    for tree in components(rest):
        unused.difference_update(tree)
        pay.update(joint(tree, U, P, e, assigned, stats))
    for i in unused:
        for batch in (assigned[i], internal[i]):
            if batch:
                common = frozenset.intersection(*batch)
                check(len(common) >= 3, "missing common face")
                pay.add(frozenset(sorted(common)[:3]))
    check(all(len(c) == 3 for c in pay), "wrong face size")
    check(len(pay) <= 3 * len(m) + len(empty), "over budget")
    check(all(faces(t) & pay for t in f), "missed set")
    return pay
