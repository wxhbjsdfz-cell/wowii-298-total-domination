# Finite checks

The tables are deterministic aggregates. Run `bash checks/reproduce.sh` from the repository root with Python 3.10+, a C++17 compiler (GCC or Clang), and [nauty](https://users.cecs.anu.edu.au/~bdm/nauty/) 2.9.3. Use `GENG=/path/to/geng CXX=clang++ bash checks/reproduce.sh` to override the defaults. Some distributions use the name `nauty-geng`. The script compiles in a temporary directory, regenerates both files and requires byte-for-byte equality.

## Exact census

[The C++ program](../checks/census.cpp) reads one connected simple graph per graph6 line. We ran `geng -cq n` for each order from 3 through 10. For each representative and **every** required subset $U$, including the empty and full sets, two algorithms compute $\tau(G,U)$, the least size of a set $D$ satisfying $U\subseteq N(D)$.

- Fix $x\in U$ and branch on every neighbour $y$ of $x$, then look up $U\setminus N(y)$ in a table of smaller masks.
- Enumerate all $D$, record the smallest size for each union of open neighbourhoods, then take minima over supersets by a subset transform.

Any discrepancy stops the program on the offending graph. [census.csv](census.csv) covers 11,989,762 graphs and 12,134,404,752 pairs of a representative and a subset. Symmetric subsets on a representative count separately. The 11 graphs with $\gamma_t=a+1$ are allowed by entry 298. None contains a four-cycle. Exactly 221 subsets across the representatives require a positive correction to the uncorrected estimate in Theorem 8.

| Columns | Interpretation |
| --- | --- |
| `n, graphs, demands` | Order, number of representatives, number of masks ($2^n$ per representative). |
| `with_leaves, cutoff_two` | At least one leaf, or first unaffordable degree $d_{a+1}=2$, respectively. |
| `with_C4, with_C4k, with_odd_cycle` | Has a four-cycle, a cycle of length divisible by four, or an odd cycle, respectively. Chords are allowed. |
| `gamma_eq_a_plus_1` | The extra one is necessary. |
| `weight_tight, conj298_tight, conj299_tight` | Equality in $6\gamma_t\le3n+2\ell+s$, entry 298, or entry 299, respectively. |
| `size_tight` | $2\gamma_t=m+\ell+c$, with $c=0$ if a multiple-of-four cycle exists, else 1 if an odd cycle exists, else 2. |
| `leaves_high, leaves_low, leaves_plus_1` | Has a leaf and, respectively, $d_{a+1}\ge3$, $d_{a+1}=2$, or $\gamma_t=a+1$. |
| `parity_saves` | Low cutoff, no multiple-of-four cycle, an odd cycle present and $m+\ell$ even. |
| `sharp_partial, correction_needed` | **Masks** attaining the first bound in Theorem 8, or violating that bound with the correction removed, respectively. |

The other counts in the table are graph counts. In the implementation the correction is computed only when $6\tau$ reaches or exceeds the uncorrected right side. Otherwise nonnegativity already gives strict inequality.

## Constructive checks

[exercise.py](../checks/exercise.py) ran both colouring and covering procedures on 12,111 graph representatives of orders 3 through 8. It separately called the specified-demand algorithm on all 2,963,088 masks, recomputing the correction from two-edge paths and checking the returned set. In [exercise.json](exercise.json) `nonempty` counts masks where the indicated set is nonempty. `steps` counts reduction steps, not graphs. These trace counts can depend on the labelling chosen by the graph generator.

The fast [unit tests](../checks/test_proof.py) need no graph generator. They cover all labelled connected graphs on 3 through 5 vertices, all families of distinct nonempty rows on four elements, repeated rows, disconnected inputs with partial requirements, cycles, examples of equality, and rejected inputs.

## Classification and construction of hosts

Run `bash checks/reproduce_classification.sh` with the same tools. It compares two further result files byte for byte. The [fast companion tests](../checks/test_classification.py) can be run with Python alone.

[The structural check](../checks/classification.cpp) reads the graph directly, computes $a$ from a histogram of degrees, and tests for a total dominating set of size at most $a$ by branching on every neighbour of a currently uncovered vertex. A failed test triggers the same search at $a+1$. Independently, it tests the three families in Theorem 1 of [the companion](../paper/equality.pdf). The C++ implementation collapses components of degree-two vertices and forms an open packing greedily. The [Python recognizer](../code/extremal.py) follows maximal paths and propagates forced marks from the leaves.

| Orders | Included graphs | Count | Exceptional cycles | Exceptional thetas | Marked trees | Trees with replacements |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| 3–10 | All connected | 11,989,762 | 6 | 1 | 3 | 1 |
| 11–15 | Connected, at most $n+1$ edges | 1,574,891 | 4 | 2 | 8 | 5 |
| Total | | 13,564,653 | 10 | 3 | 11 | 6 |

In [classification.csv](classification.csv), `within_budget` counts $\gamma_t\le a$. The four other classes count $\gamma_t=a+1$. There were 30 exceptional graphs and no disagreements. Orders 3–10 cover the same representatives as the main study, so the graph totals must not be added. The larger orders in this table cover only the stated edge range.

[The host check](../checks/hosts.py) ran [forcing.py](../code/forcing.py) on all 273,191 connected representatives on 3–9 vertices. It directly optimized total domination on each input and on each of the 104 returned hosts. It checked edge containment, the equality and the proposed optimum. It also checked that all 244 connected nonempty edge subsets of the exceptional representatives, keeping just their incident vertices, were correctly recognized as nonforcing. These are subsets before identifying isomorphic graphs. See [hosts.json](hosts.json).

The finite checks can detect implementation mistakes. In particular, a successful search for a counterexample host proves the negative decision for that input. The universal positive decisions use the classification proof. The checks alone cannot prove them.
