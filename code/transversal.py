"""Small hitting sets for indexed rows. Python 3.10+, standard library only.

Implements the mixed transversal inequality of J. J. Gebendorfer.
The terminal triple case uses an elementary matching algorithm. Row IDs
stay distinct when rows coincide or become equal during a reduction.
"""
from __future__ import annotations

from collections import defaultdict

Rows = dict[int, set[int]]
COST = {1: 4, 2: 2, 3: 1}


def check(ok: bool, message: str) -> None:
    if not ok:
        raise ValueError(message)


def incidence(rows: Rows) -> dict[int, set[int]]:
    result = defaultdict(set)
    for i, row in rows.items():
        for v in row:
            result[v].add(i)
    return result


def quarter_matching(edges: dict[int, tuple[int, int]]) -> tuple[set[int], list[dict]]:
    """Return a matching using at least one quarter of the edges.

    The input is a loopless multigraph of maximum degree three. Each edge
    ID is an element that belongs to exactly two of the remaining triples.
    """
    at = defaultdict(set)
    parallel = defaultdict(list)
    for e, (u, v) in sorted(edges.items()):
        check(u != v, "the matching graph has a loop")
        at[u].add(e)
        at[v].add(e)
        parallel[tuple(sorted((u, v)))].append(e)
    check(all(len(es) <= 3 for es in at.values()), "maximum degree exceeds three")
    matching = set()
    log = []
    live = set(edges)

    def take(e: int, reason: str) -> int:
        u, v = edges[e]
        check(e in at[u] and e in at[v], "matching reused a vertex")
        matching.add(e)
        gone = at[u] | at[v]
        live.difference_update(gone)
        for f in gone:
            i, j = edges[f]
            at[i].remove(f)
            at[j].remove(f)
        log.append(dict(case=reason, element=e, rows=[u, v], deleted_edges=len(gone)))
        return len(gone)

    # A bundle can only disappear as a whole when an endpoint is matched.
    for (u, _), bundle in sorted(parallel.items()):
        if len(bundle) >= 2 and bundle[0] in at[u]:
            check(take(bundle[0], "parallel pair") <= 4, "parallel-edge charge")

    # The residual multigraph is now simple. A nonisolated vertex of
    # degree at most two provides one unit of slack for the next step.
    def credit():
        return int(any(0 < len(es) < 3 for es in at.values()))

    while live:
        before = credit()
        e = min(live, key=lambda t: (sum(len(at[x]) for x in edges[t]), t))
        cost = take(e, "simple pair")
        after = credit()
        check(cost+before <= 4+after, "matching credit failed")
        log[-1].update(credit_before=before, credit_after=after)
    check(4*len(matching) >= len(edges), "matching too small")
    return matching, log


def triples(q: set[int], rows: Rows) -> tuple[set[int], list[dict]]:
    """Construct a transversal with 4|D| <= |q| + number of triples."""
    check(all(len(row) == 3 and row <= q for row in rows.values()), "expected triples")
    chosen, log = set(), []
    left = dict(rows)
    while left:
        at = incidence(left)
        v = min(at, key=lambda x: (-len(at[x]), x))
        if len(at[v]) < 3:
            # Rows are vertices. Elements shared by two rows are multiedges.
            edges = {x: tuple(sorted(ids)) for x, ids in at.items() if len(ids) == 2}
            pairs, steps = quarter_matching(edges)
            log.extend(steps)
            chosen.update(pairs)
            covered = {i for x in pairs for i in edges[x]}
            for i in sorted(set(left)-covered):
                x = min(left[i])
                chosen.add(x)
                log.append(dict(case="single triple", row=i, element=x))
            break
        chosen.add(v)
        log.append(dict(case="triple incidence", element=v, rows=sorted(at[v])))
        for i in at[v]:
            del left[i]
    check(all(row & chosen for row in rows.values()), "missed a triple")
    check(4*len(chosen) <= len(q)+len(rows), "triple bound failed")
    return chosen, log


def potential(q: set[int], rows: Rows) -> int:
    return 2*len(q)+sum(COST[len(row)] for row in rows.values())


def mixed_cover(q: set[int], rows: Rows) -> tuple[set[int], list[dict]]:
    """Construct a transversal for nonempty rows of arbitrary sizes.

    Trimming is safe since we hit genuine subsets of the original rows.
    All choices, including tie breaks, are deterministic. No exact search.
    """
    check(all(row and row <= q for row in rows.values()), "invalid row")
    rest = set(q)
    left = {i: set(sorted(row)[:3]) for i, row in rows.items()}
    budget = potential(rest, left)
    chosen, log = set(), []
    while left:
        before = potential(rest, left)
        at = incidence(left)
        score = {v: sum(COST[len(left[i])] for i in ids) for v, ids in at.items()}
        u = min(at, key=lambda x: (-score[x], x))
        delete = {u}
        if score[u] >= 4:
            name = "heavy incidence"
        else:
            pair = min((i for i in left if len(left[i]) == 2), default=None)
            if pair is None:
                check(len(left) <= len(rest), "too many triples")
                extra, steps = triples(rest, left)
                chosen.update(extra)
                log.extend(steps)
                break
            name = "two-entry row"
            u, v = sorted(left[pair], key=lambda x: (-len(at[x]), x))
            delete = {u, v}
        chosen.add(u)
        rest.difference_update(delete)
        for i in at[u]:
            del left[i]
        for v in delete - {u}:
            for i in at[v] - at[u]:
                check(len(left[i]) == 3, "a shrinking row is not a triple")
                left[i].remove(v)
        after = potential(rest, left)
        check(before >= after+6, "insufficient potential drop")
        log.append(dict(case=name, element=u, removed=sorted(delete), rows=sorted(at[u]),
                        before=before, after=after))
    check(chosen <= q and all(row & chosen for row in rows.values()), "unhit row")
    check(6*len(chosen) <= budget, "mixed transversal bound failed")
    return chosen, log
