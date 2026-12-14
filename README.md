# Cycle lengths that force the total domination bound

**OpenAI Codex · Xiaohan Wang**

14 December 2026 · Research preprints · [Cite this work](CITATION.cff)

**Graffiti.pc 298** · [English preprint](paper/wow298.pdf) · [中文论文](paper/wow298-zh.pdf) · [中文说明](README.zh-CN.md) · [Lean statement and proof](formal/Wow298/Main.lean) · [Verification guide](formal/README.md)

For which integers $r\ge3$ does **every** finite simple connected graph containing a cycle of length $r$ satisfy $\gamma_t(G)\le a(G)$?

**Exactly the multiples of four.** If $4\nmid r$, the cycle $C_r$ itself has $\gamma_t(C_r)=a(C_r)+1$. Containment allows chords. Taking $r=4$ and using the general upper bound gives the full inequality in [Written on the Wall II](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/), entry 298, for connected graphs on at least three vertices.

$$
\gamma_t(G)\le a(G)+\mathbf{1}[G\text{ contains no }C_4].
$$

A total dominating set has a neighbour of every vertex, including every vertex of the set. Its minimum size is $\gamma_t$. The annihilation number $a$ is the largest number of the smallest degrees whose sum does not exceed the number of edges.

## What proves it

1. Colour a cycle with the repeating pattern 0011. When its length is a multiple of four, every vertex on it sees both colours. Extend the colouring, fixing any pending vertex first. Each new vertex with $t\ge2$ old neighbours can be charged to its $t-1$ extra edges.
2. Add a neighbour to the missing colour class at each deficient vertex. Both classes now totally dominate. Their sizes sum to at most $m+\ell$ for this seed, where $m$ counts edges and $\ell$ counts leaves.
3. A separate degree estimate gives $\gamma_t\le a$ if and only if $2\gamma_t\le m+\ell$. The [paper](paper/wow298.pdf) proves this estimate and its transversal ingredients, including a bound for prescribed open neighbourhoods.
4. On a cycle, equality in the covering count would make each chosen vertex adjacent to exactly one chosen vertex. They pair off, so a set of size half the order requires a multiple of four.

[Jonas J. Gebendorfer's manuscript](https://github.com/google-deepmind/formal-conjectures/issues/7242) already proves the general $a+1$ bound, the mixed transversal inequality and the full degree estimate. It explicitly distinguishes the four-cycle question. The paper here gives the cyclic argument and the converse for every length. It also derives entry 299, already a consequence of those earlier estimates. See [source and scope notes](SOURCES.md).

## When is the extra one necessary?

The [companion paper](paper/equality.pdf) · [中文补充论文](paper/equality-zh.pdf) gives an exact classification. In a connected graph of order at least three, $\gamma_t=a+1$ occurs in just three families.

1. A cycle whose length is not divisible by four.
2. Three internally disjoint paths with the same two ends, each of length $1$ modulo four.
3. A tree marked so that every leaf is marked, no vertex of degree at least three is marked, and every vertex has exactly one marked neighbour. Optionally replace any marked leaves by cycles of length $4k+2$ with $k\ge1$. Each replacement deletes the leaf and identifies one cycle vertex with its former neighbour.

This also determines which connected subgraphs force the stronger bound in every connected host of order at least three. The distinction is visible in [two hexagons joined by four edges](examples/hexagons_distance_four.json).

```sh
python3 code/extremal.py examples/hexagons_distance_four.json
python3 code/forcing.py examples/hexagons_distance_four.json
python3 checks/test_classification.py
```

The input has $\gamma_t=a=8$. The first program returns `exceptional: false`. The second returns `forces: false` and a 17-vertex graph containing the input, with $\gamma_t=10$ and $a=9$. Both tests take linear time with adjacency lists and constant-time lookup. A positive classification includes an optimal set. A negative forcing decision includes a host, with the original vertex labels preserved.

**Proof coverage.** The [main paper](paper/wow298.pdf) and the [movable-defect and odd-cycle arguments](formal/Wow298/Movable.lean) in Section 2 of the companion have Lean proofs. The complete three-family classification and the host construction have written proofs and computational checks. They have not been fully formalized.

## Check a witness in seconds

Use Python 3.10 or newer. The programs use only its standard library.

```sh
python3 code/domination.py examples/cycle8.json > proof.json
python3 code/verify.py examples/cycle8.json proof.json
python3 checks/test_proof.py
```

The first two commands construct and check a set of size four. For the opposite case try `python3 code/domination.py --exact examples/cycle6.json`. The answer is four even though the annihilation number is three.

| Input | Meaning |
| --- | --- |
| `n`, `edges` | Vertices numbered from zero through $n-1$, each undirected edge listed once. |
| `cycle` (optional) | Distinct labels around a cycle, without repeating the first. The program detects four-cycles itself and otherwise searches for an odd cycle. Supply a longer multiple-of-four cycle to use it as a seed. |
| `required` (optional) | Switch to prescribed open neighbourhoods. This mode allows disconnected graphs. No required vertex may be isolated and no adjacent pair of leaves may both be required. |
| `--exact` | Also compute an optimum by exponential search. Use on small graphs. |

The default algorithm is polynomial and returns a set, a bound and a construction trace. The separate [verifier](code/verify.py) checks the set and inequalities against the input. It does not verify the trace or certify optimality. [Worked inputs](examples/) include a chorded four-cycle, a two-corona and a sharp three-vertex example for the correction term.

## Reproduce the evidence

- **Lean 4.33.1** · Run `bash formal/check.sh` with [Elan](https://github.com/leanprover/elan), Git, Bash and Python 3. A first build fetches dependencies. The [audit](formal/Wow298.lean) checks the transitive axioms of 29 results, including [the classification of cycle lengths](formal/Wow298/Sharpness.lean). Use `--online` to compare the 343 declaration bytes and the definition files against [the pinned question](https://github.com/google-deepmind/formal-conjectures/blob/eb1bda3cbf965245e2d4eac3dfd770616559b9f3/FormalConjectures/WrittenOnTheWallII/GraphConjecture298.lean).
- **Finite checks** · Run `bash checks/reproduce.sh` with a C++17 compiler and nauty's `geng`. Two exact algorithms agreed for all **11,989,762** connected graph representatives of orders 3 through 10 and **12,134,404,752** subsets of their vertices. See [methods and results](results/README.md). Run `bash checks/reproduce_classification.sh` for the second study, with **13,564,653** graphs in total. Orders 11 through 15 include only graphs with at most $n+1$ edges. The two samples overlap. These tests are separate from the general proof.
- **Typesetting** · Both [English](paper/wow298.tex) and [Chinese](paper/wow298-zh.tex) editions include the complete proof. From `paper/` compile each with `tectonic` or run XeLaTeX twice. Both editions use STIX Two Text and STIX Two Math. The Chinese edition uses xeCJK with Fandol Song. The fonts are part of TeX Live. See [building the PDFs](paper/README.md).

**Contributions and status.** OpenAI Codex is an AI system. It developed the proofs, wrote the code and drafted the manuscripts. Xiaohan Wang initiated the project, set the research brief and directed publication. These preprints have not undergone external peer review. Mathematical priority and catalogue status are separate from the machine check.
