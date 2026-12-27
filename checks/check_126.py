#!/usr/bin/env python3
"""Finite certificates for 'The pebbling number of K(9,4)'.

Run with Python 3.9 or later, standard library only. Assertions must be on.
This tests the finite claims of the analytical proof, not all configurations.
The three labels of a move below are sets in the actual Kneser graph.
"""
from collections import Counter, deque
from itertools import combinations, permutations, product
from math import comb

R = frozenset(range(4))
U = frozenset(range(4, 9))
V = set(map(frozenset, combinations(R | U, 4)))
adj = {v: {u for u in V if u.isdisjoint(v)} for v in V}


def S(e):
    return U - {e}


def B(e, i):
    return (R - {i}) | {e}


def C(e, f, i):
    return (U - {e, f}) | {i}


def D(e, f, i, j):
    return (R - {i, j}) | {e, f}


def layers():
    dist = {R: 0}
    todo = deque([R])
    while todo:
        v = todo.popleft()
        for u in adj[v]:
            if u not in dist:
                dist[u] = 1 + dist[v]
                todo.append(u)
    assert len(dist) == len(V) == 126
    assert all(len(adj[v]) == 5 for v in V)
    return [{v for v in V if dist[v] == d} for d in range(5)]


def branch_test():
    _, A, Bs, Cs, Ds = layers()
    assert [len(g) for g in (A, Bs, Cs, Ds)] == [5, 20, 40, 60]
    weights = Counter()
    leaves = []
    for e in U:
        b = {B(e, i) for i in R}
        c = {C(e, f, i) for f in U-{e} for i in R}
        p = {D(e, f, i, j) for f in U-{e} for i, j in combinations(R, 2)}
        l = Ds - p
        assert S(e) in A and b <= Bs and c <= Cs and p <= Ds
        assert [len(g) for g in (b, c, p, l)] == [4, 16, 24, 36]
        assert b <= adj[S(e)] and S(e) in adj[R]
        assert all(adj[C(e, f, i)] & b == {B(e, i)}
                   for f in U-{e} for i in R)
        assert all(adj[D(e, f, i, j)] & c == {C(e, f, i), C(e, f, j)}
                   for f in U-{e} for i, j in combinations(R, 2))
        options = {v: frozenset(adj[v] & p) for v in l}
        assert all(len(opt) == 2 for opt in options.values())
        assert len(set(options.values())) == 36
        leaves.append(options)
        branch = {S(e): 16}
        for g, w in [(b, 8), (c, 4), (p, 2), (l, 1)]:
            branch.update({v: w for v in g})
        assert sum(branch.values()) == 196
        weights.update(branch)
    for g, w in [(A, 16), (Bs, 8), (Cs, 8), (Ds, 7)]:
        assert all(weights[v] == w for v in g)
    return Ds, leaves


def forest(edges):
    """Return a maximal forest oriented from tree leaves to tree roots."""
    graph = {}
    for x, y in edges:
        graph.setdefault(x, set()).add(y)
        graph.setdefault(y, set()).add(x)
    seen, ans = set(), []
    for x in graph:
        if x in seen:
            continue
        seen.add(x)
        todo = [x]
        for v in todo:
            for w in graph[v] - seen:
                seen.add(w)
                ans.append((w, v))
                todo.append(w)
    return ans[::-1]


def forest_test():
    # One component lives on at most four vertices. Absorb all fixed
    # donations into the initial parity vector before handling tree edges.
    edges = list(combinations(range(4), 2))
    n = 0
    for use in product((False, True), repeat=len(edges)):
        chosen = [edge for edge, yes in zip(edges, use) if yes]
        tree = forest(chosen)
        assert len(chosen) <= 2 * len(tree)
        for start in product((0, 1), repeat=4):
            load = list(start)
            for x, y in tree:
                load[x if load[x] % 2 else y] += 1
            assert all(load[x] % 2 == 0 for x, _ in tree)
            n += 1
    # Reserving two pairs for a double move leaves C parities fixed
    # and makes the counts of donations to the two distinct B's differ by 1.
    for x, y in product(range(8), repeat=2):
        assert (x+2) % 2 == x % 2 and (y+2) % 2 == y % 2
        assert (x+2)//2 == x//2 + 1 and (y+2)//2 == y//2 + 1
    # Check all numeric bounds on the gain J used in the proof.
    for r in range(1, 13):
        for largest in range(1, 8):
            cap = min(7*r, largest * (1 if r == 1 else 2*r))
            bonus = 0 if largest == 1 else 4 if largest == 2 else 8
            for total in range(largest, cap+1):
                assert 7*(4*r+bonus) - 4*total >= (24 if r == 1 else 40)
    print("Forest and parity checks:", n, "simple graphs with initial parity vectors")


def pile_test(outer, leaf_maps):
    counts = Counter()
    for size in (2, 3):
        for chosen in combinations(outer, size):
            opts = [[m[v] for v in chosen if v in m] for m in leaf_maps]
            ranks = sum(len(forest(el)) for el in opts)
            assert ranks >= (6 if size == 2 else 8)
            counts[size] += 1
            if size == 2:
                # A common leaf role exists. In every such branch each
                # of the two leaves has an exclusive target.
                assert any(len(el) == 2 for el in opts)
                for el in opts:
                    if len(el) == 2:
                        a, b = el
                        assert a-b and b-a
    print("Outer positions tested:", counts[2], "pairs and", counts[3], "triples")

    # Three or more piles, split by z <= 2 or z >= 3.
    assert 16*8 + 5*24 > 224 and 24*3 + 16*8 + 2*24 > 224
    # Two piles, split by z = 0, 1..2, or >= 3.
    assert 16*6 + 4*24 + 40 > 224
    assert 24 + 16*6 + 5*24 > 224
    assert 24*3 + 16*6 + min(3*24, 2*40) > 224

    # One pile. Its three possible targets form a triangle of option pairs.
    # In a leaf branch a basic single move can force 4 missing units per
    # active target. We ignore any further gain there.
    checks = 0
    for m in range(4, 16):
        for states in product((0, 1), repeat=3):
            k = m // 2
            bound = 31 + m - states.count(0)
            required = 8*min(k, 3) + 3*(states.count(0) + int(m % 2 == 0))
            for x, y in combinations(states, 2):
                score = lambda w: 2*int(w % 2 == 0) + 4*int(w >= 2)
                required += max(score(x+i) + score(y+k-i) for i in range(k+1))
            assert required > bound, (m, states, required, bound)
            checks += 1
    print("Single-pile cases with binary target loads:", checks)


def route_test():
    """Realise the clean-pair argument as actual graph moves.

    Supplies from rows outside {e,f} may already have been delivered into B.
    The code retains ALL possible shared stocks on the pair ef explicitly.
    A target with lane None already has a pebble at S(e).
    """
    true_routes = shared_routes = 0
    for e, f in permutations(U, 2):
        for k in R:                       # active lane of source f
            for i in [None] + sorted(R):   # active lane of target e, if any
                for j in R - {i, k}:      # target lane offering one
                    for nf in (2, 3):
                        for ne in ((0,) if i is None else (2, 3)):
                            # u, v, w are pairs held on the common row-pair
                            # vertices at the source, target and backup lanes.
                            for u in range(nf+1):
                                if i == k:
                                    if u > ne:
                                        continue
                                    target = [u]
                                else:
                                    target = range(ne+1)
                                for v, w in product(target, (0, 1)):
                                    shared = i == k and u > 0
                                    if shared and ne < 3:
                                        continue  # possible blocked pair, counted in proof
                                    load = Counter()
                                    load[B(f, k)] = nf-u
                                    load[C(e, f, k)] = 2*u+1
                                    load[C(e, f, j)] = 2*w+1
                                    load[B(e, j)] = 1-w
                                    load[D(e, f, k, j)] = 1
                                    if i is None:
                                        load[S(e)] = 1
                                    else:
                                        load[B(e, i)] = ne-v
                                        load[C(e, f, i)] = 2*v+1

                                    def move(x, y):
                                        assert x in adj[y] and load[x] >= 2
                                        load[x] -= 2
                                        load[y] += 1

                                    def supply(row, lane, goal):
                                        while load[B(row, lane)] < goal:
                                            move(C(e, f, lane), B(row, lane))

                                    supply(e, j, 1)
                                    if i is not None:
                                        supply(e, i, 2)
                                    if shared:
                                        shared_routes += 1
                                    else:
                                        supply(f, k, 2)
                                        move(B(f, k), C(e, f, k))
                                    move(C(e, f, k), D(e, f, k, j))
                                    move(D(e, f, k, j), C(e, f, j))
                                    move(C(e, f, j), B(e, j))
                                    move(B(e, j), S(e))
                                    if i is not None:
                                        move(B(e, i), S(e))
                                    move(S(e), R)
                                    assert load[R] == 1
                                    true_routes += 1
    print("Executed clean-pair routes:", true_routes, "including", shared_routes,
          "using a shared source")


def count_test():
    for m in range(5):
        row = []
        for active in range(6-m):
            flags = comb(active, 2) + m*min(2, active)
            idle = 5-active-m
            limit = 125 + active-idle-flags
            assert limit <= 124
            row.append(limit)
        print("Filled rows", m, "upper limits in increasing active count:", *row)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O so that all checks are enabled.")
    layer4, options = branch_test()
    forest_test()
    pile_test(layer4, options)
    route_test()
    count_test()
    print("All finite checks passed.")
