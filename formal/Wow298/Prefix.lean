import Wow298.Basic

/-!
# Matching the two definitions of the annihilation number

This file proves the bridge independently of the main argument.
The official statement uses the maximum over submultisets. The register,
paper and executable code use the affordable prefix of the sorted degrees.
-/

namespace Wow298

open Finset SimpleGraph

private lemma first_k_cheapest {short full : List ℕ}
    (hsub : short.Sublist full) (hs : full.Pairwise (· ≤ ·)) :
    (full.take short.length).sum ≤ short.sum := by
  induction hsub with
  | slnil => simp
  | @cons u t a h ih =>
    obtain ⟨hl, ht⟩ := List.pairwise_cons.mp hs
    apply le_trans _ (ih ht)
    have hlen := h.length_le
    cases he : u.length with
    | zero => simp
    | succ k =>
      have hk : k < t.length := by omega
      have hav := hl _ (List.getElem_mem hk)
      rw [List.take_succ_eq_append_getElem hk, List.sum_append]
      simp only [List.take_succ_cons, List.sum_cons]
      omega
  | @cons_cons u t a h ih =>
    have ht := (List.pairwise_cons.mp hs).2
    simpa only [List.length_cons, List.take_succ_cons, List.sum_cons] using
      Nat.add_le_add_left (ih ht) a

private lemma sum_prefix {s : Multiset ℕ} {d : List ℕ} (hs : s ≤ (d : Multiset ℕ))
    (hsort : d.Pairwise (· ≤ ·)) : (d.take s.card).sum ≤ s.sum := by
  let l := s.sort (· ≤ ·)
  have hl : (l : Multiset ℕ) = s := Multiset.sort_eq _ _
  rw [← hl] at hs ⊢
  obtain ⟨r, hperm, hsub⟩ := Multiset.coe_le.mp hs
  rw [Multiset.coe_card, Multiset.sum_coe, ← hperm.length_eq, ← hperm.sum_eq]
  exact first_k_cheapest hsub hsort

private lemma last_eq {l : List ℕ} (hne : l ≠ []) : l.getLast! = l.getLast hne := by
  cases l with
  | nil => contradiction
  | cons _ _ => rfl

/-- Equivalence to the sorted-prefix formula, for all finite simple graphs. -/
theorem prefix_eq {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) [DecidableRel G.Adj] :
    G.annihilationNumber = G.annihilationNumber' := by
  let d := G.degreeMultiset.sort (· ≤ ·)
  have hd : (d : Multiset ℕ) = G.degreeMultiset := Multiset.sort_eq _ _
  have hsort : d.Pairwise (· ≤ ·) := Multiset.pairwise_sort _ _
  have hlen : d.length = Fintype.card α := by
    rw [← Multiset.coe_card, hd]
    simp [degreeMultiset]
  have hsum : d.sum = 2 * G.edgeFinset.card := by
    rw [← Multiset.sum_coe, hd]
    exact G.sum_degrees_eq_twice_card_edges
  let test := fun k : ℕ => decide ((d.take k).sum ≤ (d.drop k).sum)
  let l := (List.range (Fintype.card α + 1)).filter test
  have mem (k : ℕ) : k ∈ l ↔ k ≤ d.length ∧ (d.take k).sum ≤ G.edgeFinset.card := by
    simp only [l, test, List.mem_filter, List.mem_range, decide_eq_true_eq]
    have := d.sum_take_add_sum_drop k
    omega
  have hzero : 0 ∈ l := (mem 0).mpr (by simp)
  have hne := List.ne_nil_of_mem hzero
  have hsorted : l.Pairwise (· ≤ ·) :=
    (List.pairwise_lt_range.filter test).imp (fun h => Nat.le_of_lt h)
  change G.annihilationNumber = l.getLast!
  rw [last_eq hne]
  apply le_antisymm
  · apply Finset.sup_le
    intro s hs
    rw [mem_filter, mem_Iic] at hs
    have hs' := hs.1
    rw [← hd] at hs'
    have hk : s.card ≤ d.length := Multiset.card_le_card hs'
    have hcost := (sum_prefix hs' hsort).trans hs.2
    exact hsorted.rel_getLast ((mem _).mpr ⟨hk, hcost⟩)
  · let k := l.getLast hne
    obtain ⟨hk, hcost⟩ := (mem k).mp (List.getLast_mem hne)
    let s : Multiset ℕ := d.take k
    have hsub : s ≤ G.degreeMultiset := by
      rw [← hd]
      exact Multiset.coe_le.mpr (List.take_sublist k d).subperm
    have hmem : s ∈ (Finset.Iic G.degreeMultiset).filter
        (fun M => M.sum ≤ G.edgeFinset.card) :=
      mem_filter.mpr ⟨mem_Iic.mpr hsub, hcost⟩
    have hc : s.card = k := by simp [s, List.length_take, Nat.min_eq_left hk]
    exact hc.symm.le.trans (Finset.le_sup (f := Multiset.card) hmem)

end Wow298
