"""Tests for the companion paper. All calculations here use the standard library."""
import json
import random
import sys
import unittest
from itertools import combinations, combinations_with_replacement, product
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "code"))
from domination import annihilation, connected, exact_cover, graph, neighbors
from extremal import classify
from forcing import complete_host, connect, edge_list, grow, report


def append_cycle(g, v, length):
    x = grow(g, v, length-1)
    connect(g,x,v)


def ring(n):
    g = graph(1,[])
    append_cycle(g,0,n)
    return g


def theta(lengths):
    g = graph(2,[])
    for d in lengths:
        x = grow(g,0,d-1)
        connect(g,x,1)
    return g


def barbell(first, second, distance):
    g = ring(first)
    v = grow(g,0,distance)
    append_cycle(g,v,second)
    return g


def from_file(name):
    data = json.loads((ROOT/"examples"/(name+".json")).read_text(encoding="utf8"))
    return graph(data["n"],data["edges"])


def relabel(g, r):
    labels = list(range(len(g)))
    r.shuffle(labels)
    return graph(len(g),[(labels[u],labels[v]) for u,v in edge_list(g)])


def strict(g):
    return 2*len(exact_cover(g,set(g)))-annihilation(g)["m"]-annihilation(g)["leaves"]


class ExtremalTests(unittest.TestCase):
    def cross(self,g):
        got = classify(g)
        a = annihilation(g)["a"]
        k = len(exact_cover(g,set(g)))
        self.assertLessEqual(k,a+1)
        self.assertEqual(got["exceptional"],k>a,g)
        self.assertEqual(strict(g)>0,k>a,g)
        if got["exceptional"]:
            self.assertEqual(k,got["gamma_t"])
            self.assertEqual(len(set(got["chosen"])),k)
            self.assertEqual(neighbors(g,got["chosen"]),set(g))
        return got

    def test_cycles(self):
        for n in range(3,21):
            g = ring(n)
            self.assertEqual(self.cross(g)["exceptional"], n%4 != 0)
            self.assertEqual(report(g)["forces"],n%4 == 0)
            grow(g,0,1)
            self.assertEqual(self.cross(g)["exceptional"],False)
            self.assertEqual(report(g)["forces"],n%4 != 2)

    def test_thetas(self):
        for lengths in combinations_with_replacement(range(1,9),3):
            if lengths[1] == 1:
                continue
            g = theta(lengths)
            self.assertEqual(self.cross(g)["exceptional"], all(d%4==1 for d in lengths))
        for lengths in ((1,5,5),(3,3,3),(5,5,5),(1,5,9)):
            for v in range(sum(lengths)-1):
                g = theta(lengths)
                grow(g,v,1)
                self.assertFalse(self.cross(g)["exceptional"])
                self.assertTrue(report(g)["forces"])

    def test_two_hexagons(self):
        # Vertex 0 is the sole common vertex.
        g = from_file("two_hexagons_shared")
        self.assertEqual(annihilation(g)["a"],6)
        self.assertEqual(neighbors(g,{0,1,2,3,7,8}),set(g))
        self.assertEqual(len(exact_cover(g,set(g))),6)
        self.assertTrue(report(g)["forces"])
        h = from_file("two_hexagons_path")
        cert = self.cross(h)
        self.assertEqual((cert["family"],cert["gamma_t"]),("decorated_tree",8))
        self.assertEqual(annihilation(h)["a"],7)

    def test_barbells(self):
        for a,b,d in product((3,5,6,10),(3,5,6),range(8)):
            g=barbell(a,b,d)
            ok = a%4==b%4==2
            self.assertEqual(self.cross(g)["exceptional"],ok and d%4==3)
            self.assertEqual(report(g)["forces"],not (ok and d>=3))

    def test_leaf_exchange(self):
        r = random.Random(298)
        for n in range(2,11):
            for _ in range(13):
                g = graph(n, [(v,r.randrange(v)) for v in range(1,n)])
                v = r.randrange(n)
                t = {x:g[x].copy() for x in g}
                grow(t,v,1)
                for k in (1,2):
                    c = {x:g[x].copy() for x in g}
                    append_cycle(c,v,4*k+2)
                    self.assertEqual(strict(c),strict(t))
                    self.assertEqual(self.cross(relabel(c,r))["exceptional"],strict(t)>0)

    def test_all_labelled_through_five(self):
        for n in range(3,6):
            edges = list(combinations(range(n),2))
            for k in range(len(edges)+1):
                for es in combinations(edges,k):
                    g = graph(n,es)
                    if connected(g):
                        self.cross(g)

    def test_forcing_and_containment(self):
        # Every connected edge subgraph of an exceptional graph must
        # itself be nonforcing, even when it is not an equality example.
        rng = random.Random(3301)
        for g in (theta((1,5,5)),barbell(6,6,3),ring(7)):
            for _ in range(80):
                h = relabel(g,rng)
                for x,y in edge_list(h):
                    if rng.random()<.5:
                        h[x].remove(y)
                        h[y].remove(x)
                        if not connected(h):
                            connect(h,x,y)
                out = report(h)
                self.assertFalse(out["forces"])
                target = graph(**out["host"])
                self.assertTrue(all(h[v]<=target[v] for v in h))
                self.cross(target)
        for n in (1,2):
            g = graph(n, [] if n==1 else [(0,1)])
            self.assertEqual(len(complete_host(g)),6)
        for d in range(1,6):
            g = ring(10)
            grow(g,0,2)
            grow(g,d,4)
            self.assertEqual(report(g)["forces"],d%4 != 1)

    def test_triple_decoration(self):
        g = graph(1,[])
        # A centre, three paths of lengths 2, 2, 1 and three end cycles.
        for d in (2,2,1):
            v = grow(g,0,d)
            append_cycle(g,v,6)
        self.assertEqual(self.cross(g)["family"],"decorated_tree")

    def test_long_inputs(self):
        # No recursion is needed, even for a long path.
        g=graph(10002,[(i,i+1) for i in range(10001)])
        self.assertEqual(classify(g)["gamma_t"],5002)
        self.assertTrue(classify(theta((1,10001,10001)))["exceptional"])
        self.assertTrue(classify(barbell(6,6,10003))["exceptional"])


if __name__ == "__main__":
    unittest.main(verbosity=2)
