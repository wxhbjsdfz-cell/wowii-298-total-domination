"""Unit tests and small independent enumeration. Run with Python 3.10+."""
import json
import random
import sys
import unittest
from itertools import combinations, combinations_with_replacement
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "code"))
from domination import (annihilation, certificate, color_cover, connected, exact_cover,
                        four_cycle, graph, neighbors, odd_cycle, weight, weighted_cover)
from transversal import mixed_cover, quarter_matching
from verify import verify


def subsets(xs):
    for k in range(len(xs)+1):
        for part in combinations(xs, k):
            yield set(part)


def brute(g, req):
    # Direct definition, independent of the dynamic program and reductions.
    return next(s for s in subsets(g) if all(any(x in g[v] for x in s) for v in req))


def load(name):
    return json.loads((ROOT / "examples" / (name + ".json")).read_text(encoding="utf8"))


def example(name):
    data = load(name)
    return graph(data["n"], data["edges"])


class ProofTests(unittest.TestCase):
    def test_examples(self):
        for path in (ROOT / "examples").glob("*.json"):
            data = load(path.stem)
            g = example(path.stem)
            if "required" in data:
                chosen, c = weighted_cover(g, data["required"])
                self.assertEqual(verify(data, dict(c, size=len(chosen))), len(chosen))
                continue
            c = certificate(g, data.get("cycle"), exact=True)
            self.assertEqual(verify(data,c),c["size"])
            self.assertEqual(len(brute(g, set(g))), c["gamma_t"])
            self.assertEqual(neighbors(g, c["chosen"]), set(g))
            self.assertLessEqual(c["size"], c["bound"])
        self.assertEqual(certificate(example("cycle6"), exact=True)["gamma_t"], 4)
        self.assertEqual(certificate(example("cycle6"))["a"], 3)
        self.assertEqual(certificate(example("two_corona"))["size"], 6)
        self.assertEqual(certificate(example("four_cycle_with_tail"))["bound"], 3)

    def test_sharp_correction(self):
        chosen, log = weighted_cover(example("partial_path"), {0,1})
        self.assertEqual(log["free_ends"], [2])
        self.assertEqual(6*len(chosen), log["six_bound"])
        self.assertEqual(len(brute(example("partial_path"),{0,1})), 2)
        # Here vertex 2 already has its own required leaf. Do not count it twice.
        g = graph(4, [(0,1),(1,2),(2,3)])
        self.assertEqual(weighted_cover(g,{0,1,3})[1]["free_ends"], [])
        # Two required arms may have the very same free partner.
        g = graph(5, [(0,1),(1,2),(2,3),(3,4)])
        self.assertEqual(weighted_cover(g,{0,1,3,4})[1]["free_ends"], [2])

    def test_quarter_matching(self):
        # The first step costs five and the last costs one on K4.
        m, log = quarter_matching(dict(enumerate(combinations(range(4),2))))
        self.assertEqual([step["deleted_edges"] for step in log], [5,1])
        self.assertEqual(len(m),2)
        # The quarter bound is attained by a triangle with one doubled edge.
        m, log = quarter_matching(dict(enumerate([(0,1),(0,1),(1,2),(0,2)])))
        self.assertEqual((len(m), log[0]["deleted_edges"]), (1,4))
        self.assertEqual(quarter_matching({}), (set(), []))

    def test_transversals(self):
        q = set(range(4))
        nonempty = list(subsets(q))[1:]
        def check_family(rows):
            chosen, _ = mixed_cover(q,rows)
            b = 2*len(q)+sum((0,4,2,1,1)[len(row)] for row in rows.values())
            self.assertTrue(all(chosen & row for row in rows.values()))
            self.assertLessEqual(6*len(chosen),b)
        for r in range(16):
            for fam in combinations(nonempty, r):
                check_family(dict(enumerate(fam)))
        for r in range(1,5):
            for fam in combinations_with_replacement(nonempty, r):
                check_family(dict(enumerate(fam)))

    def test_transversal_steps(self):
        # Realize the complete graph K4 as the pair graph of four triples.
        rows = {v:set() for v in range(4)}
        for i,(x,y) in enumerate(combinations(range(4),2)):
            rows[x].add(i)
            rows[y].add(i)
        self.assertEqual(mixed_cover(set(range(6)), rows)[1][0]["case"],"simple pair")
        for name, sets in [
            ("heavy incidence", [{0}]),
            ("two-entry row", [{0,1},{0,2,3},{1,4,5}]),
            ("triple incidence", [{0,1,2}]*3),
            ("parallel pair", [{0,1,2}]*2),
            ("single triple", [{0,1,2}]),
        ]:
            steps = mixed_cover(set(range(6)),dict(enumerate(sets)))[1]
            self.assertEqual(steps[0]["case"],name)

    def test_disconnected_demands(self):
        # Include an isolated free vertex and a partially required edge.
        g = graph(7, [(0,1),(2,3),(2,4),(2,5)])
        chosen, info = weighted_cover(g,{0,2,3,4,5})
        self.assertEqual(info["stars"], [2])
        self.assertEqual(len(chosen), 3)
        self.assertEqual(weighted_cover({},())[0],set())

    def test_rejections(self):
        with self.assertRaises(ValueError):
            graph(3, [(0,1),(1,0)])
        with self.assertRaises(ValueError):
            graph(3, [(0,0)])
        with self.assertRaises(ValueError):
            certificate(graph(4, [(0,1),(2,3)]))
        with self.assertRaises(ValueError):
            weighted_cover(graph(3, [(0,1)]), {2})
        with self.assertRaises(ValueError):
            weighted_cover(graph(2, [(0,1)]))
        with self.assertRaises(ValueError):
            color_cover(example("cycle6"), range(2))
        with self.assertRaises(ValueError):
            color_cover(example("cycle6"), [0,1,2,3])
        with self.assertRaises(ValueError):
            color_cover(example("cycle6"), [0,1,0,1])

        with self.assertRaises(ValueError):
            verify(load("cycle6"), {"chosen":[0,2,4],"size":3,"a":3,"bound":4})
        with self.assertRaises(ValueError):
            mixed_cover({1}, {0:set()})

    def test_all_labelled_through_five(self):
        seen = 0
        for n in range(3,6):
            for edges in subsets(list(combinations(range(n),2))):
                g = graph(n,edges)
                if not connected(g):
                    continue
                seen += 1
                cert = certificate(g,exact=True)
                self.assertEqual(verify({"n":n,"edges":list(edges)},cert),cert["size"])
                a = max(len(s) for s in subsets(g) if sum(len(g[v]) for v in s) <= len(edges))
                self.assertEqual(a, cert["a"])
                for req in subsets(g):
                    opt = len(brute(g, req))
                    self.assertEqual(len(exact_cover(g,req)), opt)
                    chosen, _ = weighted_cover(g,req)
                    self.assertLessEqual(6*len(chosen),weight(g,req))
                    self.assertTrue(req <= neighbors(g,chosen))
        self.assertEqual(seen, 4+38+728)

    def test_random_and_cycle_seeds(self):
        rng = random.Random(298299)
        for n in range(4,21):
            for _ in range(12):
                ring = 4*rng.randint(1,n//4)
                edges = {tuple(sorted((i,(i+1)%ring))) for i in range(ring)}
                edges.update((rng.randrange(i),i) for i in range(ring,n))
                p = rng.random()**3
                edges.update(e for e in combinations(range(n),2) if rng.random()<p)
                g = graph(n,edges)
                cert = certificate(g,range(ring))
                self.assertLessEqual(cert["size"],cert["a"])
                for cycle in (range(ring),None,four_cycle(g)):
                    d, log = color_cover(g,cycle)
                    self.assertEqual(neighbors(g,d), set(g))
                    self.assertLessEqual(2*len(d),log["twice_bound"])
                req = {v for v in g if rng.getrandbits(1)}
                chosen, _ = weighted_cover(g,req)
                self.assertTrue(req <= neighbors(g,chosen))

    def test_seams_and_parity(self):
        for n in range(3,31):
            g = graph(n,[(i,(i+1)%n) for i in range(n)])
            _, info = color_cover(g,range(n))
            self.assertEqual(len(info["exemptions"]), (0,1,2,1)[n%4])
            self.assertEqual(bool(odd_cycle(g)), bool(n%2))
        odd = certificate(example("odd_with_tail"))
        self.assertEqual(odd["a"], odd["bound"])
        self.assertIsNone(odd["four_cycle"])
        self.assertIsNotNone(certificate(example("chorded_four"))["four_cycle"])

    def test_sharp_families(self):
        for n in (6,10,14,18):
            g = graph(n, [(i,(i+1)%n) for i in range(n)])
            self.assertEqual(annihilation(g)["a"]+1, len(exact_cover(g,set(g))))
        for k in range(3,14):
            edges = [(i,(i+1)%k) for i in range(k)]
            edges += [(i,i+k) for i in range(2*k)]
            g = graph(3*k,edges)
            self.assertEqual(annihilation(g)["a"],2*k)
            self.assertEqual(6*len(weighted_cover(g)[0]),weight(g,set(g)))


if __name__ == "__main__":
    unittest.main(verbosity=2)
