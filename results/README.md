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
