import Wow298.Matching
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Attach

/-!
# The Chvátal–McDiarmid inequality for triples

Choose any element in three or more rows and discard those rows.
Once every element occurs at most twice, elements in two rows define
a loopless subcubic multigraph on the row indices. Match a quarter
of its edges, preserving multiplicities throughout.
-/

namespace Wow298.Rows

open Finset

variable {V I : Type*} [DecidableEq V]

def Hits (J : Finset I) (N : I → Finset V) (D : Finset V) : Prop :=
  ∀ i ∈ J, ∃ v ∈ D, v ∈ N i

def incid (J : Finset I) (N : I → Finset V) (v : V) : Finset I :=
  J.filter (fun i => v ∈ N i)

@[simp] lemma mem_incid {J : Finset I} {N : I → Finset V} {v : V} {i : I} :
    i ∈ incid J N v ↔ i ∈ J ∧ v ∈ N i := mem_filter

lemma count (Q : Finset V) (J : Finset I) (N : I → Finset V)
    (hsub : ∀ i ∈ J, N i ⊆ Q) :
    (∑ v ∈ Q, (incid J N v).card) = ∑ i ∈ J, (N i).card := by
  simp only [incid, card_eq_sum_ones, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro i hi
  rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr (hsub i hi)]

omit [DecidableEq V] in
/-- Fallback for individual rows. Reusing a representative is allowed. -/
lemma one_per_row (Q : Finset V) (J : Finset I) (N : I → Finset V)
    (hsub : ∀ i ∈ J, N i ⊆ Q) (hne : ∀ i ∈ J, (N i).Nonempty) :
    ∃ D : Finset V, D ⊆ Q ∧ Hits J N D ∧ D.card ≤ J.card := by
  classical
  have hex : ∀ i : J, ∃ v, v ∈ N i.val := fun i => hne i.val i.property
  choose f hf using hex
  refine ⟨J.attach.image f, ?_, ?_, card_image_le.trans (le_of_eq card_attach)⟩
  · intro v hv
    obtain ⟨i, _, rfl⟩ := mem_image.mp hv
    exact hsub _ i.property (hf i)
  · intro i hi
    let x : J := ⟨i, hi⟩
    exact ⟨f x, mem_image_of_mem f (mem_attach _ x), hf x⟩

private lemma sparse_triples (Q : Finset V) (J : Finset I) (N : I → Finset V)
    (hsub : ∀ i ∈ J, N i ⊆ Q) (hthree : ∀ i ∈ J, (N i).card = 3)
    (hdeg : ∀ v ∈ Q, (incid J N v).card ≤ 2) :
    ∃ D : Finset V, D ⊆ Q ∧ Hits J N D ∧ 4 * D.card ≤ Q.card + J.card := by
  classical
  let f := incid J N
  let E := Q.filter fun v => (f v).card = 2
  have htwo : ∀ v ∈ E, (f v).card = 2 := fun _ hv => (mem_filter.mp hv).2
  have hcount : 3 * J.card ≤ Q.card + E.card := by
    have hp : ∀ v ∈ Q, (f v).card ≤ 1 + (if (f v).card = 2 then 1 else 0) := by
      intro v hv
      have : (f v).card ≤ 2 := hdeg v hv
      split <;> omega
    have hc := sum_le_sum hp
    have he : ∑ v ∈ Q, (f v).card = J.card * 3 :=
      (count Q J N hsub).trans (sum_const_nat hthree)
    rw [he, sum_add_distrib, sum_const_nat (m := 1) (fun _ _ => rfl), mul_one, ← card_filter] at hc
    unfold E
    omega
  have hstar : ∀ i, (Pairs.starAt f E i).card ≤ 3 := by
    intro i
    by_cases hi : i ∈ J
    · have hs : Pairs.starAt f E i ⊆ N i :=
        fun _ hv => (mem_incid.mp (mem_filter.mp hv).2).2
      exact (card_le_card hs).trans (hthree i hi).le
    · have hem : Pairs.starAt f E i = ∅ := by
        apply eq_empty_of_forall_notMem
        exact fun _ hv => hi (mem_incid.mp (mem_filter.mp hv).2).1
      simp [hem]
  obtain ⟨M, hM, hdis, hsize⟩ := Pairs.quarter_matching f E htwo hstar
  let B := M.biUnion f
  have hb : B ⊆ J := by
    intro i hi
    obtain ⟨v, _, hv⟩ := mem_biUnion.mp hi
    exact (mem_incid.mp hv).1
  have hbc : B.card = M.card * 2 :=
    (card_biUnion hdis).trans (sum_const_nat (fun _ hv => htwo _ (hM hv)))
  have hleft := card_sdiff_add_card_eq_card hb
  obtain ⟨Y, hY, hhit, hy⟩ := one_per_row Q (J \ B) N
    (fun _ hi => hsub _ (mem_sdiff.mp hi).1)
    (fun i hi => card_pos.mp (by rw [hthree i (mem_sdiff.mp hi).1]; decide))
  refine ⟨M ∪ Y, union_subset (subset_trans hM (filter_subset _ _)) hY, ?_, ?_⟩
  · intro i hi
    by_cases hiB : i ∈ B
    · obtain ⟨v, hv, hvi⟩ := mem_biUnion.mp hiB
      exact ⟨v, mem_union_left _ hv, (mem_incid.mp hvi).2⟩
    · obtain ⟨v, hv, hvi⟩ := hhit i (mem_sdiff.mpr ⟨hi, hiB⟩)
      exact ⟨v, mem_union_right _ hv, hvi⟩
  · have := card_union_le M Y
    omega

/-- Restoring the chosen element covers every deleted row. -/
lemma restore [DecidableEq I] (J : Finset I) (N : I → Finset V) (v : V)
    {D : Finset V} (hd : Hits (J \ incid J N v) N D) :
    Hits J N (insert v D) := by
  intro i hi
  by_cases e : v ∈ N i
  · exact ⟨v, mem_insert_self _ _, e⟩
  obtain ⟨w, hw, he⟩ := hd i (mem_sdiff.mpr ⟨hi, fun h => e (mem_incid.mp h).2⟩)
  exact ⟨w, mem_insert_of_mem hw, he⟩

lemma residual [DecidableEq I] {Q : Finset V} {J : Finset I} {N : I → Finset V}
    (hsub : ∀ i ∈ J, N i ⊆ Q) (v : V) :
    ∀ i ∈ J \ incid J N v, N i ⊆ Q.erase v := by
  intro i hi w hw
  obtain ⟨hj, hv⟩ := mem_sdiff.mp hi
  refine mem_erase.mpr ⟨?_, hsub i hj hw⟩
  rintro rfl
  exact hv (mem_incid.mpr ⟨hj, hw⟩)

/-- Indexed triple transversal inequality, including repeated rows. -/
theorem triple_cover (Q : Finset V) (J : Finset I) (N : I → Finset V)
    (hsub : ∀ i ∈ J, N i ⊆ Q) (hthree : ∀ i ∈ J, (N i).card = 3) :
    ∃ D : Finset V, D ⊆ Q ∧ Hits J N D ∧ 4 * D.card ≤ Q.card + J.card := by
  classical
  induction Q using Finset.strongInductionOn generalizing J with
  | _ Q ih =>
    by_cases high : ∃ v ∈ Q, 3 ≤ (incid J N v).card
    · obtain ⟨v, hv, hh⟩ := high
      have hsmall := erase_ssubset hv
      obtain ⟨D, hD, hhit, hsize⟩ := ih (Q.erase v) hsmall (J \ incid J N v)
        (residual hsub v) (fun _ hi => hthree _ (mem_sdiff.mp hi).1)
      refine ⟨insert v D, insert_subset hv (subset_trans hD (erase_subset _ _)),
        restore J N v hhit, ?_⟩
      have hcard := card_erase_add_one hv
      have hinc := card_sdiff_add_card_eq_card
        (show incid J N v ⊆ J from filter_subset _ _)
      have := card_insert_le v D
      omega
    · push Not at high
      exact sparse_triples Q J N hsub hthree (fun v hv => Nat.le_of_lt_succ (high v hv))

end Wow298.Rows
