# Question, prior results and attribution

## Source of the problem

The [University of Houston–Downtown catalogue](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/) maintains Ermelinda DeLaViña's *Written on the Wall II* list of Graffiti.pc conjectures. We used the record with numeric ID 298 and announcement date 1 March 2007. At the time of the check on 14 December 2026 (Shanghai time), the record had status `open`. The live catalogue may change. Definitions 94, 89 and 73 respectively specify total domination, the sorted-degree annihilation number and the indicator of having **no** four-cycle. The last definition allows chords.

| Catalogue file | SHA-256 observed |
| --- | --- |
| [Conjectures](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/files/conjectures.json) | `014eca35a9a339807e6585144b4cd1e8a4db5ef41b94bc297da69bcab7399d1a` |
| [Definitions](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/files/definitions.json) | `3939e996f49620ca3a59244f503f921a70fcfd297008afbf682c440b85ce2418` |
| [Comments](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/files/comments.json) | `ef66848ac0747cd99afc4a855ecbe4e3c6e536f859318486ef4758e41aa43ae0` |

The pinned [Formal Conjectures file](https://github.com/google-deepmind/formal-conjectures/blob/eb1bda3cbf965245e2d4eac3dfd770616559b9f3/FormalConjectures/WrittenOnTheWallII/GraphConjecture298.lean) also marks the statement as a research question. Its source revision and digests are recorded in [audit_sources.py](formal/audit_sources.py).

## Earlier work

The inequality with a constant extra one was studied for [trees](https://doi.org/10.1016/j.dam.2012.09.006), [cactus and block graphs](https://doi.org/10.26493/1855-3974.1378.11d), [quasi-trees and composite graphs](https://doi.org/10.1016/j.disc.2022.112965) and [graphs of minimum degree two](https://arxiv.org/abs/2609.10795v2). These are distinct from a statement that removes the extra one whenever a four-cycle occurs.

Jonas J. Gebendorfer's *A mixed transversal bound and the total-domination–annihilation conjecture* (11 October 2026) is attached to [issue 7242](https://github.com/google-deepmind/formal-conjectures/issues/7242). The PDF consulted had SHA-256 `af5d0ad00cebc2e615a23a5d3c33a7513e028dcc9914cfde0a025c3536e75501`. See also [the related Lean work](https://github.com/google-deepmind/formal-conjectures/pull/7388).

- We credit that manuscript for the general $a+1$ theorem, the mixed-row inequality, the degree profile $6\gamma_t\le3n+2\ell+s$, the high-cutoff case, the use of support vertices and the two-corona example. These imply the inequality in entry 299 as well.
- The triple-row theorem goes back to [Tuza](https://doi.org/10.1016/0012-365X(90)90354-K) and [Chvátal and McDiarmid](https://doi.org/10.1007/BF01191201). Our exposition includes a greedy matching proof for that ingredient.
- We give a seed extension and repair argument, a classification of the forcing single cycle lengths, a direct comparison with the edge-and-leaf bound and a prescribed-demand inequality with a sharp correction term. Mathematical priority has not been adjudicated. The [bibliography](paper/references.tex) gives the remaining details.

## Third-party files and authorship

The three source files in [formal/official](formal/official) are unmodified copies from the pinned Formal Conjectures revision. Copyright 2026 The Formal Conjectures Authors. The corresponding [Apache License 2.0](formal/official/LICENSE) is included. The same attribution applies to the theorem declaration in [Main.lean](formal/Wow298/Main.lean). That file supplies a proof and additional results in place of the original open problem and uses local imports. The upstream problem file itself is not imported. Mathlib, Lean and nauty are external dependencies.

The byline is **OpenAI Codex, Xiaohan Wang**. OpenAI Codex is an AI system that developed the proofs, wrote the code and drafted the manuscripts. Xiaohan Wang initiated the project, set the research brief and directed publication. The byline records contributions to this GitHub preprint. It does not imply institutional endorsement or peer review.
