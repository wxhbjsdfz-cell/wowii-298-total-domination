import Wow298.Cycles
import Wow298.Budget
import Wow298.Prefix

/-!
# The total-domination bound with a four-cycle indicator

The full-demand weight bound is obtained above from a specified-demand
cover using Gebendorfer's mixed transversal theorem. The threshold argument
then leaves the edge-and-leaf scale, where a cyclic seed can save one vertex.
-/

namespace Wow298

open Finset SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The earlier universal inequality, using an edge as the initial seed. -/
theorem universal (hG : G.Connected) (hn : 3 ≤ Fintype.card V) :
    G.totalDominationNumber ≤ G.annihilationNumber + 1 := by
  have hedge := edge_bound G hG (by omega)
  have hcases := budget_cases G hG hn
  omega

/-- A cycle of any positive length divisible by four removes the extra one. -/
theorem four_multiple (hG : G.Connected) (hn : 3 ≤ Fintype.card V)
    {n : ℕ} (cy : HasCycle G n) (hm : 4 ∣ n) :
    G.totalDominationNumber ≤ G.annihilationNumber := by
  have hc := cycle_bound G hG (by omega) cy
  rw [cycleCost, if_pos (Nat.mod_eq_zero_of_dvd hm)] at hc
  have hcases := budget_cases G hG hn
  omega

/-- A second way to remove the extra one, using parity and an odd cycle. -/
theorem odd_cycle_even_sum (hG : G.Connected) (hn : 3 ≤ Fintype.card V)
    {n : ℕ} (cy : HasCycle G n) (ho : Odd n)
    (he : Even (G.edgeFinset.card + (leaves G).card)) :
    G.totalDominationNumber ≤ G.annihilationNumber := by
  have hc := cycle_bound G hG (by omega) cy
  obtain ⟨k, hk⟩ := ho
  obtain ⟨t, ht⟩ := he
  have hcost : cycleCost n = 1 := by unfold cycleCost; split_ifs <;> omega
  rw [hcost] at hc
  have hcases := budget_cases G hG hn
  omega

/-- The related catalogue entry 299, a consequence already of the earlier
budget results and the universal inequality. -/
theorem corollary299 (hG : G.Connected) (hn : 3 ≤ Fintype.card V) :
    G.totalDominationNumber ≤ G.annihilationNumber + (twos G).card := by
  have hcases := budget_cases G hG hn
  have hleaf := pendant_budget G (all_valid G hG hn)
  have hgeneral := universal G hG hn
  omega

/-- When the degree sum over vertices of degrees one and two fits the
edge budget, no restriction on cycles is needed. -/
theorem low_degrees_fit (hG : G.Connected) (hn : 3 ≤ Fintype.card V)
    (hbudget : (leaves G).card + 2 * (twos G).card ≤ G.edgeFinset.card) :
    G.totalDominationNumber ≤ G.annihilationNumber := by
  have hcases := budget_cases G hG hn
  omega

end Wow298

namespace WrittenOnTheWallII.GraphConjecture298

open SimpleGraph

variable {α : Type*} [Fintype α] [DecidableEq α]

open scoped Classical in
/-- The statement matches FormalConjectures/WrittenOnTheWallII/GraphConjecture298.lean
at eb1bda3cbf965245e2d4eac3dfd770616559b9f3. Chords are permitted. -/
theorem conjecture298 (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hn : 2 < Fintype.card α) :
    G.totalDominationNumber ≤ G.annihilationNumber +
      if ∃ a b c d : α, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
        G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a then 0 else 1 := by
  split
  · rename_i h4
    obtain ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, eab, ebc, ecd, eda⟩ := h4
    have cy := Wow298.hasCycle_four G hab hac had hbc hbd hcd eab ebc ecd eda
    exact Wow298.four_multiple G h hn cy (dvd_refl 4)
  · exact Wow298.universal G h hn

open scoped Classical in
/-- Same inequality with the sorted degrees used in the register. -/
theorem sorted_prefix_version (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hn : 2 < Fintype.card α) :
    G.totalDominationNumber ≤ G.annihilationNumber' +
      if ∃ a b c d : α, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
        G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a then 0 else 1 := by
  rw [← Wow298.prefix_eq]
  exact conjecture298 G h hn

end WrittenOnTheWallII.GraphConjecture298
