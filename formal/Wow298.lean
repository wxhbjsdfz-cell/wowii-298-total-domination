import Wow298.Movable

/-!
# Audit the dependency closure of the advertised results

The build fails on an axiom outside the standard set. An unproved
declaration in an unrelated module cannot certify one of these results.
-/

open Lean in
run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let results := [
    ``WrittenOnTheWallII.GraphConjecture298.conjecture298,
    ``WrittenOnTheWallII.GraphConjecture298.sorted_prefix_version,
    ``Wow298.cycle_length_iff,
    ``Wow298.movable_defect,
    ``Wow298.proper_odd_cycle,
    ``Wow298.odd_cycle_exception_iff,
    ``Wow298.bound_of_triangle,
    ``Wow298.bound_of_cycle_copy,
    ``Wow298.cycle_sharp,
    ``Wow298.regular_obstruction,
    ``Wow298.prefix_eq,
    ``Wow298.extend_colouring,
    ``Wow298.bound_from_seed,
    ``Wow298.edge_bound,
    ``Wow298.cycle_bound,
    ``Wow298.four_multiple,
    ``Wow298.odd_cycle_even_sum,
    ``Wow298.low_degrees_fit,
    ``Wow298.corollary299,
    ``Wow298.Demands.partial_bound,
    ``Wow298.Demands.profile_bound,
    ``Wow298.Pairs.quarter_matching,
    ``Wow298.Rows.triple_cover,
    ``Wow298.Rows.mixed_cover,
    ``Wow298.full_bound,
    ``Wow298.annihilation_upper,
    ``Wow298.edge_leaf_iff,
    ``Wow298.universal,
    ``Wow298.budget_test]
  for decl in results do
    let axioms ← Lean.collectAxioms decl
    for name in axioms do
      unless allowed.contains name do
        throwError "{decl} depends on an unexpected axiom: {name}"
    logInfo m!"{decl} uses {axioms}"
