"""Decide whether a connected subgraph forces gamma_t <= a in all connected hosts.

For a nonforcing input, construct an exceptional host. Its vertex set starts
with the input labels, so the containment map is always the identity.
"""
from __future__ import annotations

import argparse
import json
from pathlib import Path

from domination import Graph, connected, graph
from extremal import chains, classify
from transversal import check


def connect(g, u, v):
    check(u != v and v not in g[u], "invalid new edge")
    g[u].add(v)
    g[v].add(u)


def grow(g, x, length):
    """Append a path of new vertices and return its far endpoint."""
    for _ in range(length):
        v = len(g)
        g[v] = set()
        connect(g, x, v)
        x = v
    return x


def edge_list(g: Graph):
    return [[x,y] for x in g for y in g[x] if x < y]


def complete_host(g: Graph) -> Graph | None:
    """Return an exceptional connected supergraph, or None if G forces.

    The original labels must be the integers 0,...,n-1. No edits to G.
    """
    check(set(g) == set(range(len(g))) and connected(g), "need connected graph on 0,...,n-1")
    h = {v: set(g[v]) for v in g}
    if len(g) <= 2:
        grow(h, len(g)-1, 6-len(g))
        return h
    if classify(g)["exceptional"]:
        return h
    if all(len(s) == 2 for s in g.values()):
        return None
    paths = chains(g)

    # A subgraph of the 1 mod 4 theta can retain a single cycle and two
    # nonempty tails, one at each endpoint of the missing part of one arm.
    high = [x for x in g if len(g[x]) == 3]
    if len(paths) == 4 and len(high) == 2:
        ends = set(high)
        arms = [p for p in paths if {p[0], p[-1]} == ends]
        tails = [p if len(g[p[0]]) == 1 else p[::-1] for p in paths
                 if len(g[p[0]]) == 1 or len(g[p[-1]]) == 1]
        if (len(arms) == len(tails) == 2 and {p[-1] for p in tails} == ends
                and all((len(p)-1) % 4 == 1 for p in arms)):
            r = sum(len(p)-1 for p in tails)
            x = grow(h, tails[0][0], (-r) % 4)
            connect(h, x, tails[1][0])
            return h

    # Otherwise all cycles must be pendant. No root can carry two cycles,
    # and the root must have just one edge leading out of its cycle.
    rings = [p for p in paths if p[0] == p[-1]]
    if len(rings) != sum(map(len, g.values()))//2 - len(g)+1:
        return None
    anchors, interior = set(), set()
    for p in rings:
        if (len(p)-1) % 4 != 2 or len(g[p[0]]) != 3:
            return None
        anchors.add(p[0])
        interior.update(p[1:-1])
    if any(g[v] & anchors for v in anchors):
        return None
    if any(len(g[v] & anchors) > 1 for v in g):
        return None

    # Regard every reduced cycle edge (anchor and new leaf) as marked.
    # Supply one marked neighbour to each remaining vertex that lacks one.
    # No unmarked vertex may end up as a leaf.
    for v in g:
        if v in anchors or v in interior:
            continue
        if not g[v] & anchors:
            grow(h, v, 2)
        elif len(g[v]) == 1:
            grow(h, v, 3)
    return h


def report(g: Graph) -> dict:
    h = complete_host(g)
    if h is None:
        return dict(forces=True)
    check(all(g[x] <= h[x] for x in g), "input is not a subgraph")
    proof = classify(h)
    check(proof["exceptional"], "host is not exceptional")
    return dict(forces=False, host=dict(n=len(h), edges=edge_list(h)), certificate=proof)


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("input", type=Path, help="JSON containing n and edges")
    args = cli.parse_args()
    data = json.loads(args.input.read_text(encoding="utf8"))
    check("required" not in data, "this test is for all vertices")
    print(json.dumps(report(graph(data["n"], data["edges"])), indent=2))


if __name__ == "__main__":
    main()
