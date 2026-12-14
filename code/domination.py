"""Construct and verify witnesses for two total domination bounds. Python 3.10+.

An undirected graph is a dictionary of sets of integer neighbours. We keep
the original vertex labels in all induced subgraphs. No third-party modules.
"""
from __future__ import annotations

import argparse
import json
from collections import deque
from functools import lru_cache
from itertools import combinations
from pathlib import Path

from transversal import check, mixed_cover

Graph = dict[int, set[int]]


def graph(n: int, edges) -> Graph:
    check(type(n) is int and n >= 0, "invalid order")
    g = {v: set() for v in range(n)}
    for u, v in edges:
        check(type(u) is int and type(v) is int and u in g and v in g, "bad label")
        check(u != v and u not in g[v], "loop or repeated edge")
        g[u].add(v)
        g[v].add(u)
    return g


def neighbors(g: Graph, chosen) -> set[int]:
    return {v for u in chosen for v in g[u]}


def connected(g: Graph) -> bool:
    if not g:
        return False
    seen = {min(g)}
    stack = list(seen)
    while stack:
        v = stack.pop()
        stack.extend(g[v] - seen)
        seen.update(g[v])
    return len(seen) == len(g)


def annihilation(g: Graph) -> dict:
    """Read the maximal affordable prefix directly from the degree sequence."""
    degrees = sorted(map(len, g.values()))
    m = sum(degrees) // 2
    a = cost = 0
    for d in degrees:
        if cost + d > m:
            break
        cost += d
        a += 1
    return dict(n=len(g), m=m, leaves=degrees.count(1), twos=degrees.count(2),
                degrees=degrees, a=a, cost=cost, cutoff=degrees[a] if a < len(g) else None)


def weight(g: Graph, required: set[int]) -> int:
    return 3 * len(g) + sum(max(0, 3 - len(g[v])) for v in required)


def isolated_pair(g: Graph, required: set[int]):
    for u in sorted(required):
        if len(g[u]) == 1:
            v = next(iter(g[u]))
            if v in required and g[v] == {u}:
                return u, v
    return None


def valid(g: Graph, required: set[int]) -> None:
    check(all(type(x) is int for x in required) and required <= set(g), "missing vertex in demand set")
    check(all(g[v] for v in required), "an isolated vertex requires a neighbor")
    check(isolated_pair(g, required) is None, "a whole K2 component is required")


def exact_cover(g: Graph, required: set[int]) -> set[int]:
    """Solve open-neighborhood set cover by exact branching, exponential in general."""
    @lru_cache(maxsize=None)
    def solve(left: frozenset[int]) -> frozenset[int]:
        if not left:
            return frozenset()
        v = min(left, key=lambda x: (len(g[x]), x))
        check(bool(g[v]), "an isolated vertex cannot be dominated")
        choices = sorted(g[v], key=lambda t: (-len(g[t] & left), t))
        best = None
        used = []
        for t in choices:
            hit = g[t] & left
            if any(hit <= old for old in used):
                continue
            used.append(hit)
            candidate = solve(left - hit) | {t}
            if best is None or len(candidate) < len(best):
                best = candidate
                if len(best) == 1:
                    break
        return best

    result = set(solve(frozenset(required)))
    solve.cache_clear()
    return result


def weighted_cover(g: Graph, required=None) -> tuple[set[int], dict]:
    """Construct a cover of a specified demand set, including the full case.

    In the notation of the paper, leaves=L, forced=S, arms=R, partners=T,
    stars=Z, rows=the indexed residual family on Q=available.
    """
    req = set(g) if required is None else set(required)
    valid(g, req)
    leaves = {v for v in req if len(g[v]) == 1}
    twos = {v for v in req if len(g[v]) == 2}
    forced = neighbors(g, leaves)
    arms = {v for v in twos if len(g[v] & leaves) == 1}
    partners = neighbors(g, arms) - leaves - forced
    free_ends = partners - req
    initial = forced | partners
    available = set(g) - leaves - initial
    stars = {v for v in req if g[v] <= leaves}
    added = {min(g[v]) for v in stars}
    unmet = req - stars - neighbors(g, initial)
    rows = {v: g[v] - leaves for v in unmet}
    extra, steps = mixed_cover(available, rows)
    chosen = initial | added | extra
    budget = 2*len(g)+len(req)+2*len(leaves)+len(twos)+len(free_ends)
    check(len(partners) <= len(arms), "too many partners")
    check(req <= neighbors(g, chosen), "uncovered demand")
    check(6*len(chosen) <= budget <= weight(g, req), "demand bound failed")
    return chosen, dict(required=sorted(req), leaves=sorted(leaves), twos=sorted(twos),
                        forced=sorted(forced), arms=sorted(arms), partners=sorted(partners),
                        free_ends=sorted(free_ends), stars=sorted(stars), added=sorted(added),
                        available=sorted(available), residual_rows=sorted(unmet), steps=steps,
                        extra=sorted(extra), six_bound=budget, chosen=sorted(chosen))


def four_cycle(g: Graph):
    """Two distinct common neighbours certify a possibly chorded four-cycle."""
    first = {}
    for y in sorted(g):
        for x, z in combinations(sorted(g[y]), 2):
            if (x, z) in first:
                return [x, first[x, z], z, y]
            first[x, z] = y
    return None


def odd_cycle(g: Graph):
    """Find a same-level edge in a breadth-first tree and close the tree path."""
    parent, depth = {}, {}
    for root in sorted(g):
        if root in depth:
            continue
        depth[root] = 0
        todo = deque([root])
        while todo:
            x = todo.popleft()
            for y in sorted(g[x]):
                if y not in depth:
                    parent[y], depth[y] = x, depth[x]+1
                    todo.append(y)
                elif depth[y] == depth[x]:
                    left, right = [x], [y]
                    while left[-1] != right[-1]:
                        left.append(parent[left[-1]])
                        right.append(parent[right[-1]])
                    return left[:-1]+right[::-1]
    return None


def color_cover(g: Graph, cycle=None) -> tuple[set[int], dict]:
    """Extend an edge or simple cyclic seed, then repair the two classes.

    With an edge seed, exempt the first endpoint. The active list contains
    at most one other degree-one vertex that can still gain a neighbour.
    """
    check(len(g) >= 2 and connected(g), "coloring needs a connected nontrivial graph")
    if cycle is None:
        root = min(g)
        seed = [root, min(g[root])]
    else:
        root = None
        seed = list(cycle)
        check(len(seed) >= 3 and all(type(v) is int for v in seed), "bad cycle")
        check(len(set(seed)) == len(seed) and set(seed) <= set(g), "bad cycle vertices")
        check(all(seed[i-1] in g[v] for i, v in enumerate(seed)), "missing cycle edge")
    color = {v: i // 2 % 2 for i, v in enumerate(seed)}
    start = set(seed)
    seed_edges = sum(len(g[v] & start) for v in seed)//2
    if root is None:
        exemptions = {v for v in start if len({color[w] for w in g[v] & start}) == 1}
        check(len(exemptions) <= (0,1,2,1)[len(seed)%4], "cyclic seam")
    else:
        exemptions = {root}
    charged = set(exemptions)
    order = list(seed)
    remaining = set(g) - start
    additions = []
    while remaining:
        active = [v for v in color if v not in charged and len(g[v] - remaining) == 1
                  and g[v] & remaining]
        check(len(active) <= 1, "active-leaf invariant failed")
        if active:
            u = active[0]
            parent = next(iter(g[u] - remaining))
            x = min(g[u] & remaining)
            color[x] = 1 - color[parent]
        else:
            x = min(remaining & neighbors(g, color))
            color[x] = 0
        t = len(g[x] - remaining)
        check(t > 0, "no edge into the current set")
        if t >= 2:
            charged.add(x)
        additions.append(dict(vertex=x, old_neighbors=t, active=active))
        order.append(x)
        remaining.remove(x)

    classes = [{v for v in g if color[v] == i} for i in (0, 1)]
    repaired = [s.copy() for s in classes]
    bad = []
    for v in sorted(g):
        for i in (0, 1):
            if not g[v] & classes[i]:
                check(v in charged or len(g[v]) == 1, "unpaid defect")
                repaired[i].add(min(g[v]))
                bad.append(v)
    check(all(neighbors(g, t) == set(g) for t in repaired), "color repair failed")
    m = sum(map(len, g.values())) // 2
    leaves = sum(len(ns) == 1 for ns in g.values())
    cap = m + leaves + len(seed) + len(exemptions) - seed_edges
    check(len(g) + len(bad) <= cap, "defect count failed")
    best = min(repaired, key=len)
    check(2 * len(best) <= cap, "color bound failed")
    return best, dict(seed=seed, seed_edges=seed_edges, exemptions=sorted(exemptions),
                      order=order, additions=additions, colors=[sorted(s) for s in classes],
                      charged=sorted(charged), defects=bad, repaired=[sorted(s) for s in repaired],
                      twice_bound=cap, chosen=sorted(best))


def certificate(g: Graph, cycle=None, exact=False) -> dict:
    """Exhibit a witness. A longer cycle may be provided in cyclic order."""
    check(len(g) >= 3 and connected(g), "expected a connected graph of order at least 3")
    out = annihilation(g)
    c4 = four_cycle(g)
    odd = odd_cycle(g) if c4 is None else None
    out["four_cycle"] = c4
    a, s, m, ell = (out[k] for k in ("a", "twos", "m", "leaves"))
    candidates = [color_cover(g, c4 or odd)]
    if cycle is not None:
        candidates.append(color_cover(g, cycle))
    colored, info = min(candidates, key=lambda p: (p[1]["twice_bound"], len(p[0])))
    weighted, details = weighted_cover(g)
    out.update(coloring=info, demands=details)
    bound = min(info["twice_bound"]//2, details["six_bound"]//6)
    if ell + 2*s > m:
        check(out["cutoff"] == 2 and a == (m+ell)//2, "degree-two cutoff failed")
    else:
        check(out["cutoff"] >= 3 and details["six_bound"]//6 <= a, "degree budget failed")
    if len(colored) <= len(weighted):
        chosen, method = colored, "coloring"
    else:
        chosen, method = weighted, "demands"
    check(neighbors(g, chosen) == set(g), "invalid total dominating set")
    check(len(chosen) <= bound <= min(a + int(c4 is None), a + s), "catalogue bounds failed")
    out.update(chosen=sorted(chosen), size=len(chosen), method=method, bound=bound)
    if exact:
        opt = exact_cover(g, set(g))
        check(len(opt) <= len(chosen), "inconsistent optimum")
        out.update(optimum=sorted(opt), gamma_t=len(opt))
    return out


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path, help="JSON with n, edges, optional cycle or required")
    parser.add_argument("--exact", action="store_true", help="also optimize by exponential search")
    args = parser.parse_args()
    data = json.loads(args.input.read_text(encoding="utf8"))
    g = graph(data["n"], data["edges"])
    if "required" in data:
        chosen, result = weighted_cover(g, data["required"])
        result["size"] = len(chosen)
        if args.exact:
            opt = exact_cover(g, set(data["required"]))
            result.update(optimum=sorted(opt), tau=len(opt))
    else:
        result = certificate(g, data.get("cycle"), args.exact)
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
