"""Recognize exactly when gamma_t = a + 1 on connected simple graphs of order >= 3.

The classification uses only degrees, paths and a marking on a tree.
Positive instances come with a minimum total dominating set. For a
negative instance the algorithm decides the inequality but does not
optimize the total domination number.
"""
from __future__ import annotations

import argparse
import json
from pathlib import Path

from domination import Graph, connected, graph, neighbors
from transversal import check


def chains(g: Graph) -> list[list[int]]:
    """List all maximal paths with internal degree two, allowing closed paths.

    Assumes a connected graph with a vertex of degree different from two.
    Only the two terminal half-edges of each path need to be remembered.
    """
    seen = set()
    out = []
    for start in g:
        if len(g[start]) == 2:
            continue
        for x in g[start]:
            if (start, x) in seen:
                continue
            path = [start, x]
            while len(g[path[-1]]) == 2:
                a, b = g[path[-1]]
                path.append(b if a == path[-2] else a)
            seen.add((start, x))
            seen.add((path[-1], path[-2]))
            out.append(path)
    return out


def tree_marking(t: Graph) -> set[int] | None:
    """Find P containing all leaves, no vertices of degree at least three,
    and exactly one neighbour of every vertex. The input must be a tree.

    A child x determines its parent's bit as 1 minus the sum of the bits of
    x's children. Every leaf has a prescribed bit, so no search is necessary.
    """
    root = next(iter(t))
    parent = {root: None}
    order = [root]
    for x in order:
        for y in t[x]:
            if y == parent[x]:
                continue
            check(y not in parent, "tree marking needs an acyclic graph")
            order.append(y)
            parent[y] = x
    check(len(order) == len(t), "tree marking needs a connected graph")
    mark = {x: int(len(t[x]) == 1) for x in t if len(t[x]) != 2}
    for x in reversed(order):
        p = parent[x]
        k = sum(mark[y] for y in t[x] if y != p)
        if p is None:
            if k != 1:
                return None
        else:
            if k > 1 or (p in mark and mark[p] != 1-k):
                return None
            mark[p] = 1-k
    return {x for x in t if mark[x]}


def pattern(seq: list[int]) -> set[int]:
    """The selected positions in a 1100 pattern."""
    return {x for i, x in enumerate(seq) if i % 4 < 2}


def classify(g: Graph) -> dict:
    """Linear graph traversal under the usual adjacency-list assumptions."""
    check(len(g) >= 3 and connected(g), "expected a connected graph on at least three vertices")

    def yes(family, chosen, **description):
        check(neighbors(g, chosen) == set(g), "construction failed to dominate")
        m = sum(map(len, g.values())) // 2
        leaves = sum(len(s) == 1 for s in g.values())
        check(2*len(chosen) > m + leaves, "construction outside the strict case")
        return dict(exceptional=True, family=family, gamma_t=len(chosen),
                    chosen=[v for v in g if v in chosen], **description)

    def no(reason):
        return dict(exceptional=False, family="none", reason=reason)

    if all(len(s) == 2 for s in g.values()):
        if len(g) % 4 == 0:
            return no("cycle of length divisible by four")
        start = next(iter(g))
        ring = [start, next(iter(g[start]))]
        while len(ring) < len(g):
            a, b = g[ring[-1]]
            ring.append(b if a == ring[-2] else a)
        return yes("cycle", pattern(ring), cycle=ring)

    paths = chains(g)
    if len(paths) == 3:
        u, v = paths[0][0], paths[0][-1]
        if u != v and all({p[0], p[-1]} == {u, v} for p in paths):
            if any((len(p)-1) % 4 != 1 for p in paths):
                return no("theta with an arm of length different from 1 modulo 4")
            arms = [p if p[0] == u else p[::-1] for p in paths]
            return yes("theta", set().union(*(pattern(p) for p in arms)), arms=arms)

    # Replace each pendant cycle by an edge to its first internal vertex.
    # The latter serves as a new leaf and keeps its old integer label.
    t = {x: set() for x in g}
    cycles = []
    for p in paths:
        if p[0] == p[-1]:
            if (len(p)-1) % 4 != 2:
                return no("pendant cycle of length different from 2 modulo 4")
            cycles.append(p[:-1])
            for x in p[2:-1]:
                del t[x]
            p = p[:2]
        for a, b in zip(p, p[1:]):
            t[a].add(b)
            t[b].add(a)
    if sum(map(len, t.values())) != 2*(len(t)-1):
        return no("a cycle remains after replacing all pendant cycles")
    marked = tree_marking(t)
    if marked is None:
        return no("the reduced tree has no admissible marking")
    chosen = set(marked)
    for c in cycles:
        check(c[0] in marked and c[1] in marked, "unmarked support or leaf")
        chosen.remove(c[1])
        chosen.update(pattern(c))
    return yes("decorated_tree" if cycles else "tree", chosen, cycles=cycles,
               marked=[v for v in t if v in marked])


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("input", type=Path, help="JSON containing n and edges")
    args = cli.parse_args()
    data = json.loads(args.input.read_text(encoding="utf8"))
    check("required" not in data, "this test is for all vertices")
    print(json.dumps(classify(graph(data["n"], data["edges"])), indent=2))


if __name__ == "__main__":
    main()
