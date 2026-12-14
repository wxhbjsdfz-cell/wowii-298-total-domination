# Checking the proof

The project pins Lean 4.33.1 in [lean-toolchain](lean-toolchain) and Mathlib v4.33.1 at `0df444a360eaa60ab8c11dca51a86af692955474` in [lake-manifest.json](lake-manifest.json). It uses three upstream definition modules. The only non-Mathlib graph theory imported from Formal Conjectures is the content of those three files. The solution of the earlier $a+1$ theorem is proved locally.

From the repository root, with Git, Bash, Python 3 and [Elan](https://github.com/leanprover/elan) installed, run

```sh
bash formal/check.sh --online
```

Omitting `--online` skips the live GitHub comparison. The normal first build still needs network access and several GB of space for Lean and Mathlib. If dependencies are already built use `--no-cache` to skip the cache download. The script parses direct Mathlib imports to fetch a smaller subset. Do not run `lake update` if you want the pinned package revisions.

## What each check establishes

1. [audit_sources.py](audit_sources.py) uses SHA-256 to check the three modules, the upstream license and the byte range starting with `theorem conjecture298` and ending just before `:= by`. These 343 bytes match the [upstream declaration](https://github.com/google-deepmind/formal-conjectures/blob/eb1bda3cbf965245e2d4eac3dfd770616559b9f3/FormalConjectures/WrittenOnTheWallII/GraphConjecture298.lean) at `eb1bda3cbf965245e2d4eac3dfd770616559b9f3`. With `--online` it also fetches and checks the pinned upstream files. The audit does not substitute for reviewing the surrounding imports, namespaces or definitions.
2. `lake --wfail build` builds the project. [Wow298.lean](Wow298.lean) calls `Lean.collectAxioms` on 29 named results. The build rejects any transitive axiom outside `propext`, `Classical.choice`, `Quot.sound`. This includes any use of `sorryAx`. The pinned definition file contains an upstream `proof_wanted` request about annihilation numbers. Our argument never invokes it and proves the equivalence directly.
3. `lake env leanchecker -v Wow298` replays local declarations. `lake env leanchecker --fresh -v Wow298` replays from a fresh environment. Both use Lean's kernel. These runs do not supply external peer review or an independent checker implementation.

## Reading order

| Paper | Lean files | Main results in namespace `Wow298` unless specified |
| --- | --- | --- |
| Definitions | [Basic](Wow298/Basic.lean), [Prefix](Wow298/Prefix.lean) | `prefix_eq` equates the submultiset and sorted-prefix definitions for all finite graphs. |
| Lemma 3 | [Extension](Wow298/Extension.lean), [Repair](Wow298/Repair.lean) | `extend_colouring`, `bound_from_seed` |
| Corollary 4 | [Repair](Wow298/Repair.lean), [Cycles](Wow298/Cycles.lean) | `edge_bound`, `cycle_bound`. In residue two Lean uses the equal-cost edge bound. |
| Lemmas 6 and 7 | [Matching](Wow298/Matching.lean), [Triples](Wow298/Triples.lean), [Mixed](Wow298/Mixed.lean) | `Pairs.quarter_matching`, `Rows.triple_cover`, `Rows.mixed_cover` |
| Theorem 8 | [Demands](Wow298/Demands.lean) | `Demands.partial_bound`, `Demands.profile_bound`. The code constructs an existential cover instead of introducing a numerical minimum. |
| Lemma 5, equations (2) and (3) | [Budget](Wow298/Budget.lean) | `full_bound`, `budget_test`, `annihilation_upper`, `edge_leaf_iff` |
| Corollary 2 | [Main](Wow298/Main.lean) | `WrittenOnTheWallII.GraphConjecture298.conjecture298` and `sorted_prefix_version`, plus `universal`, `four_multiple`, `corollary299` |
| Theorem 1 | [Sharpness](Wow298/Sharpness.lean) | `bound_of_cycle_copy`, `cycle_sharp`, `cycle_length_iff`. The last theorem uses Mathlib's graph containment on small types. The bound works at any universe level. |
| Companion paper, Section 2 | [Movable](Wow298/Movable.lean) | `movable_defect`, `proper_odd_cycle`, `odd_cycle_exception_iff`, `bound_of_triangle`. The first lemma is stated inside the host, with $k=b-1$ other possible defects. |

The full equality classification and the host construction of the companion paper are not formalized. The proof is independent of Python, the numerical census and all PDF files. Algorithm running times and the experimental counts are not formalized. The paper uses open neighbourhoods throughout. In the four-cycle predicate there are four required adjacencies, six inequalities between labels and no restrictions on the two diagonals.

## Recorded run

[The build and replay transcript](../results/lean-replay.txt) comes from a clean source directory with the pinned dependencies available locally. For that run Lake's package paths pointed to local snapshots of the pinned revisions, with the Mathlib cache preloaded. The script ran with `--online --no-cache`. The online comparison checked the definition files and declaration against the upstream GitHub revision. No previous project build artifacts were copied into the new source directory.
