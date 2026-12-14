"""Exercise the constructive algorithm on every demand set of graph6 input."""
import collections
import itertools
import json
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "code"))
from domination import certificate, color_cover, graph, weighted_cover


def decode(line):
    n = ord(line[0])-63
    if not 3 <= n <= 12:
        raise ValueError("expected a small graph6 record, no header")
    bits = "".join(format(ord(ch)-63, "06b") for ch in line[1:])
    pairs = ((v, w) for w in range(n) for v in range(w))
    if len(bits) != ((n*(n-1)//2 + 5)//6)*6:
        raise ValueError("bad graph6 length")
    return graph(n, [e for e, b in zip(pairs,bits) if b=="1"])


def run(lines):
    counts = collections.Counter()
    cases = collections.Counter()
    sets = collections.Counter()
    for line in lines:
        label = line.strip()
        if not label:
            continue
        g = decode(label)
        try:
            certificate(g)
            color_cover(g)
            counts["graphs"] += 1
            for k in range(len(g)+1):
                for req in itertools.combinations(g,k):
                    chosen, info = weighted_cover(g,req)
                    # Recheck the returned set in the input graph only.
                    if not all(any(w in chosen for w in g[v]) for v in req):
                        raise RuntimeError("unmet demand")
                    leaves = {x for x in req if len(g[x]) == 1}
                    ends = set()
                    for x in leaves:
                        y = next(iter(g[x]))
                        if y in req and len(g[y]) == 2:
                            z = next(iter(g[y] - {x}))
                            if z not in req and not g[z] & leaves:
                                ends.add(z)
                    b = 2*len(g)+len(req)+len(ends)+sum(max(3-len(g[v]),0) for v in req)
                    if 6*len(chosen) > b or b != info["six_bound"]:
                        raise RuntimeError("weight exceeded")
                    cases.update(s["case"] for s in info["steps"])
                    sets.update(name for name in ("arms", "stars", "free_ends", "partners",
                                                  "forced", "residual_rows") if info[name])
                    counts["demands"] += 1
        except Exception:
            print("Failure at",label,file=sys.stderr)
            raise
    if not counts["graphs"]:
        raise ValueError("empty graph stream")
    return dict(counts=counts, steps=cases, nonempty=sets)


if __name__ == "__main__":
    print(json.dumps(run(sys.stdin), indent=2, sort_keys=True))
