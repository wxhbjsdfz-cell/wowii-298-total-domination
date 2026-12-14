"""Check the universal forcing test on a stream of small connected graphs."""
import json
import sys
from collections import Counter
from itertools import combinations
from pathlib import Path

sys.path.insert(0,str(Path(__file__).resolve().parents[1]/"code"))
from domination import annihilation, connected, exact_cover, graph, neighbors
from exercise import decode
from extremal import classify
from forcing import complete_host, edge_list
from transversal import check


def run(lines):
    counts=Counter()
    for line in lines:
        if not line.strip():
            continue
        g=decode(line.strip())
        counts["graphs"]+=1
        result=classify(g)
        exact=len(exact_cover(g,set(g)))
        check(result["exceptional"]==(exact>annihilation(g)["a"]), "direct test")
        h=complete_host(g)
        if h is not None:
            counts["hosts"]+=1
            check(all(g[v]<=h[v] for v in g),"failed containment")
            cert=classify(h)
            k=len(exact_cover(h,set(h)))
            check(cert["exceptional"] and k==annihilation(h)["a"]+1, "invalid host")
            check(neighbors(h,cert["chosen"])==set(h) and len(cert["chosen"])==k,"witness")
        if not result["exceptional"]:
            continue
        check(h is not None,"missed an equality graph")
        # Connected nonempty edge subsets of a particular representative.
        # Distinct subsets remain separate even if they are isomorphic.
        edges=edge_list(g)
        for k in range(1,len(edges)+1):
            for subset in combinations(edges,k):
                vs=sorted({v for e in subset for v in e})
                ids={v:i for i,v in enumerate(vs)}
                x=graph(len(vs),[(ids[a],ids[b]) for a,b in subset])
                if connected(x):
                    check(complete_host(x) is not None,"missed a subgraph of an exceptional host")
                    counts["connected_edge_subsets"]+=1
    check(counts["graphs"]>0, "empty graph stream")
    return counts


if __name__ == "__main__":
    print(json.dumps(run(sys.stdin),indent=2,sort_keys=True))
