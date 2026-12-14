"""Independently check a domination witness against the input graph.

This small verifier does not import the search algorithm. It verifies the
witness and the applicable inequalities, not the trace or optional optimality.
"""
import argparse
import json
from itertools import combinations
from pathlib import Path


def require(condition, message):
    if not condition:
        raise ValueError(message)


def verify(data, witness):
    n = data["n"]
    require(type(n) is int and n >= 0, "invalid order")
    adj = {x: set() for x in range(n)}
    for x, y in data["edges"]:
        require(type(x) is int and type(y) is int and x in adj and y in adj, "bad label")
        require(x != y and y not in adj[x], "bad edge")
        adj[x].add(y)
        adj[y].add(x)
    vertices = set(adj)
    raw = witness["chosen"]
    require(type(raw) is list and all(type(v) is int and v in vertices for v in raw), "bad set")
    chosen = set(raw)
    require(len(chosen) == len(raw) == witness["size"], "size or repetition")
    labels = data.get("required", list(vertices))
    require(all(type(x) is int and x in vertices for x in labels), "bad demand")
    required = set(labels)
    require(all(adj[x] & chosen for x in required), "uncovered demand")

    leaves = {v for v in required if len(adj[v]) == 1}
    twos = {v for v in required if len(adj[v]) == 2}
    require(not any(adj[x] & leaves for x in leaves), "fully required K2")
    k = len(chosen)
    if "required" in data:
        # Reconstruct the correction set directly from the paths x-y-z.
        p = {z for z in vertices-required if not adj[z] & leaves
             and any(adj[y] & leaves for y in adj[z] & twos)}
        budget = 2*n + len(required) + 2*len(leaves) + len(twos) + len(p)
        require(6*k <= budget == witness["six_bound"], "partial bound")
        return k

    require(n > 2, "need at least three vertices")
    seen = {0}
    for _ in range(n):
        seen |= {y for x in seen for y in adj[x]}
        if len(seen) == n:
            break
    require(seen == vertices, "not connected")
    m = len(data["edges"])
    balance, a = m, 0
    for d in sorted(len(ns) for ns in adj.values()):
        balance -= d
        if balance < 0:
            break
        a += 1
    require(witness["a"] == a, "annihilation number")
    four = any(len(adj[x] & adj[y]) >= 2 for x, y in combinations(vertices, 2))
    cap = min(a+int(not four), a+len(twos), (3*n+2*len(leaves)+len(twos))//6)
    if len(leaves)+2*len(twos) <= m:
        cap = min(cap, a)
    extra = 0 if four else 2
    # An odd cycle is equivalent to failure of bipartiteness.
    part, stack = {0: 0}, [0]
    while stack:
        x = stack.pop()
        for y in adj[x]:
            if y in part:
                if part[y] == part[x]:
                    extra = min(extra, 1)
            else:
                part[y] = 1-part[x]
                stack.append(y)
    if "cycle" in data:
        c = data["cycle"]
        require(len(c) >= 3 and len(set(c)) == len(c), "not a simple cycle")
        require(all(type(v) is int and v in adj and c[i-1] in adj[v] for i,v in enumerate(c)),
                "bad cycle edge")
        extra = min(extra, (0,1,2,1)[len(c)%4])
    cap = min(cap, (m+len(leaves)+extra)//2)
    require(k <= witness["bound"] <= cap, "claimed bound")
    return k


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("input", type=Path)
    cli.add_argument("witness", type=Path)
    args = cli.parse_args()
    size = verify(json.loads(args.input.read_text(encoding="utf-8")),
                  json.loads(args.witness.read_text(encoding="utf-8")))
    print(f"Verified a set of size {size} against the input and bounds.")


if __name__ == "__main__":
    main()
