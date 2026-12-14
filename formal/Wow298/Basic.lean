import FormalConjecturesForMathlib.Combinatorics.SimpleGraph.AnnihilationNumber
import FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Domination
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Push

/-!
# Witnesses and elementary graph facts

The two official invariants are respectively a supremum over submultisets
of degrees and an infimum over cardinalities of total dominating sets.
-/

namespace Wow298
open Finset SimpleGraph

variable {V : Type*} (G : SimpleGraph V)

lemma totalDominationNumber_le_card (D : Finset V) (hD : G.IsTotalDominating (D : Set V)) :
    G.totalDominationNumber ≤ D.card :=
  Nat.sInf_le ⟨D, hD, rfl⟩

variable [Fintype V]

/-- No nonempty proper subset of a connected graph is closed under adjacency. -/
lemma closed_set_eq_univ (hg : G.Preconnected) (S : Finset V) (hne : S.Nonempty)
    (hc : ∀ u ∈ S, ∀ v, G.Adj u v → v ∈ S) : S = univ := by
  apply eq_univ_of_forall
  intro v
  obtain ⟨u, hu⟩ := hne
  obtain ⟨walk⟩ := hg u v
  induction walk with
  | nil => exact hu
  | cons e _ ih => exact ih (hc _ hu _ e)

variable [DecidableRel G.Adj]

def leaves : Finset V := univ.filter fun v => G.degree v = 1

@[simp] lemma mem_leaves {H : SimpleGraph V} [DecidableRel H.Adj] {v : V} :
    v ∈ leaves H ↔ H.degree v = 1 := by simp [leaves]

lemma card_le_annihilationNumber (S : Finset V) (hb : ∑ v ∈ S, G.degree v ≤ G.edgeFinset.card) :
    S.card ≤ G.annihilationNumber := by
  let M := S.val.map (fun v => G.degree v)
  have hm : M ≤ G.degreeMultiset := Multiset.map_le_map (val_le_iff.mpr (subset_univ S))
  have hsum : M.sum ≤ G.edgeFinset.card := hb
  have hc : M.card = S.card := Multiset.card_map _ _
  rw [← hc]
  exact le_sup (f := Multiset.card) (s := (Iic G.degreeMultiset).filter
    (fun s => s.sum ≤ G.edgeFinset.card)) (mem_filter.mpr ⟨mem_Iic.mpr hm, hsum⟩)

variable [DecidableEq V]

lemma leaves_not_adjacent (hG : G.Preconnected) (hn : 3 ≤ Fintype.card V) {u v : V}
    (hu : u ∈ leaves G) (hv : v ∈ leaves G) : ¬G.Adj u v := by
  intro e
  have unique {x y z : V} (h : x ∈ leaves G) (e₁ : G.Adj x y) (e₂ : G.Adj x z) : y = z :=
    card_le_one.mp (show (G.neighborFinset x).card ≤ 1 from (mem_leaves.mp h).le)
      y ((G.mem_neighborFinset _ _).mpr e₁) z ((G.mem_neighborFinset _ _).mpr e₂)
  have closed : ∀ x ∈ ({u,v} : Finset V), ∀ y, G.Adj x y → y ∈ ({u,v} : Finset V) := by
    intro x hx y h
    simp only [mem_insert, mem_singleton] at hx ⊢
    rcases hx with rfl | rfl
    · exact Or.inr (unique hu h e)
    · exact Or.inl (unique hv h e.symm)
  have hall := closed_set_eq_univ G hG {u,v} (by simp) closed
  have hc := congrArg Finset.card hall
  rw [card_univ, card_pair e.ne] at hc
  omega

end Wow298
