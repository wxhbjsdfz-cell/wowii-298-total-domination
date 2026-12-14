import Mathlib.Data.Finset.Union
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Push

/-!
# A matching in a loopless multigraph of maximum degree three

Edges are indexed by E. Each has a two-element endpoint set. Parallel
edges are allowed. A nonempty simple graph with a nonisolated vertex of
degree at most two gets one unit of slack. Deleting the endpoints of an
edge in a simple cubic component then costs at most five units and creates
the needed slack in the residual graph.
-/

namespace Wow298.Pairs

open Finset

variable {A I : Type*} [DecidableEq I] (f : A → Finset I) (E : Finset A)

def starAt (i : I) : Finset A := E.filter fun e => i ∈ f e

def Light : Prop := ∃ i, (starAt f E i).Nonempty ∧ (starAt f E i).card ≤ 2

open scoped Classical in
noncomputable def credit : ℕ :=
  if Set.InjOn f (E : Set A) ∧ Light f E then 1 else 0

lemma credit_le : credit f E ≤ 1 := by
  unfold credit
  split <;> decide

@[simp] lemma mem_starAt {e : A} {i : I} :
    e ∈ starAt f E i ↔ e ∈ E ∧ i ∈ f e := mem_filter

lemma pair_of_mem {e : A} {i j : I} (he : (f e).card = 2) (hne : i ≠ j)
    (hi : i ∈ f e) (hj : j ∈ f e) : f e = {i, j} := by
  symm
  exact eq_of_subset_of_card_le (insert_subset hi (singleton_subset_iff.mpr hj))
    (by rw [he, card_pair hne])

lemma other_end {e : A} {i : I} (he : (f e).card = 2) (hi : i ∈ f e) :
    ∃ j, i ≠ j ∧ f e = {i, j} := by
  obtain ⟨j, hj, hji⟩ := exists_mem_ne (show 1 < (f e).card by omega) i
  exact ⟨j, hji.symm, pair_of_mem f he hji.symm hi hj⟩

variable [DecidableEq A]

private lemma overlap (htwo : ∀ e ∈ E, (f e).card = 2) (hinj : Set.InjOn f (E : Set A))
    {i j : I} (hne : i ≠ j) : (starAt f E i ∩ starAt f E j).card ≤ 1 := by
  apply card_le_one.mpr
  intro e he d hd
  simp only [mem_inter, mem_starAt] at he hd
  exact hinj he.1.1 hd.1.1 ((pair_of_mem f (htwo e he.1.1) hne he.1.2 he.2.2).trans
    (pair_of_mem f (htwo d hd.1.1) hne hd.1.2 hd.2.2).symm)

private lemma common {i j : I} {e : A} (he : e ∈ E) (hf : f e = {i, j}) :
    e ∈ starAt f E i ∩ starAt f E j := by simp [he, hf]

/-- A degree-three vertex w distinct from the chosen endpoints and adjacent
to one of them loses at least one and at most two incident edges. -/
private lemma light_after (htwo : ∀ e ∈ E, (f e).card = 2) (hinj : Set.InjOn f (E : Set A))
    {i j w : I} (hwi : w ≠ i) (hwj : w ≠ j) (hw : (starAt f E w).card = 3)
    (hmeets : (starAt f E w ∩ starAt f E i).Nonempty) :
    Light f (E \ (starAt f E i ∪ starAt f E j)) := by
  let B := starAt f E i ∪ starAt f E j
  have he : starAt f (E \ B) w = starAt f E w \ B := by
    ext e
    simp only [mem_starAt, mem_sdiff, and_assoc, and_left_comm, and_comm]
  have hu : (starAt f E w ∩ B).card ≤ 2 := by
    unfold B
    rw [inter_union_distrib_left]
    exact (card_union_le _ _).trans
      (Nat.add_le_add (overlap f E htwo hinj hwi) (overlap f E htwo hinj hwj))
  have hl : 0 < (starAt f E w ∩ B).card :=
    card_pos.mpr (hmeets.mono (inter_subset_inter (subset_refl _) subset_union_left))
  have hb := card_sdiff_add_card_inter (starAt f E w) B
  refine ⟨w, ?_⟩
  rw [he, ← card_pos]
  omega

def blocked (i j : I) : Finset A := starAt f E i ∪ starAt f E j

private lemma blocked_card {e : A} {i j : I} (he : e ∈ E) (hf : f e = {i, j}) :
    (blocked f E i j).card + 1 ≤ (starAt f E i).card + (starAt f E j).card := by
  have hp := card_pos.mpr (show (starAt f E i ∩ starAt f E j).Nonempty from
    ⟨e, common f E he hf⟩)
  have h := card_union_add_card_inter (starAt f E i) (starAt f E j)
  unfold blocked
  omega

/-- Choose an edge whose deleted star union costs at most four, after
including the credit of the initial and residual graphs. -/
private lemma pivot (hne : E.Nonempty) (htwo : ∀ e ∈ E, (f e).card = 2)
    (hdeg : ∀ i, (starAt f E i).card ≤ 3) :
    ∃ e ∈ E, ∃ i j, f e = {i, j} ∧ (blocked f E i j).card + credit f E ≤
      4 + credit f (E \ blocked f E i j) := by
  classical
  by_cases inj : Set.InjOn f (E : Set A)
  case neg =>
    have dup : ∃ a ∈ E, ∃ b ∈ E, f a = f b ∧ a ≠ b := by
      by_contra! h
      exact inj (fun _ ha _ hb he => h _ ha _ hb he)
    obtain ⟨a, ha, b, hb, he, hne⟩ := dup
    obtain ⟨i, j, _, hf⟩ := card_eq_two.mp (htwo a ha)
    have h2 : 1 < (starAt f E i ∩ starAt f E j).card :=
      one_lt_card.mpr ⟨a, common f E ha hf, b, common f E hb (he.symm.trans hf), hne⟩
    have h := card_union_add_card_inter (starAt f E i) (starAt f E j)
    have h0 : credit f E = 0 := if_neg (fun hi => inj hi.1)
    have hi := hdeg i
    have hj := hdeg j
    refine ⟨a, ha, i, j, hf, ?_⟩
    unfold blocked
    omega
  by_cases cheap : ∃ e ∈ E, ∃ i j, f e = {i,j} ∧
      (starAt f E i).card + (starAt f E j).card ≤ 4
  · obtain ⟨e, he, i, j, hf, hcost⟩ := cheap
    refine ⟨e, he, i, j, hf, ?_⟩
    have := credit_le f E
    have := blocked_card f E he hf
    omega
  push Not at cheap
  have start : ∃ i, (starAt f E i).Nonempty ∧ (Light f E → (starAt f E i).card ≤ 2) := by
    by_cases hl : Light f E
    · obtain ⟨i, hi, hc⟩ := hl
      exact ⟨i, hi, fun _ => hc⟩
    · obtain ⟨e, he⟩ := hne
      obtain ⟨i, j, _, hf⟩ := card_eq_two.mp (htwo e he)
      exact ⟨i, ⟨e, (mem_inter.mp (common f E he hf)).1⟩, fun h => (hl h).elim⟩
  obtain ⟨i, ⟨e, hi⟩, hsmall⟩ := start
  obtain ⟨he, hif⟩ := (mem_starAt f E).mp hi
  obtain ⟨j, _, hf⟩ := other_end f (htwo e he) hif
  have high := cheap e he i j hf
  have hi3 := hdeg i
  have hj3 := hdeg j
  obtain ⟨d, hd, hdne⟩ := exists_mem_ne (show 1 < (starAt f E i).card by omega) e
  obtain ⟨hdE, hid⟩ := (mem_starAt f E).mp hd
  obtain ⟨w, hiw, hfw⟩ := other_end f (htwo d hdE) hid
  have hwj : w ≠ j := by
    intro heq
    subst w
    exact hdne (inj hdE he (hfw.trans hf.symm))
  have hmeet := common f E hdE hfw
  have hw : (starAt f E w).card = 3 := by
    have hw3 := hdeg w
    have high' := cheap d hdE i w hfw
    by_contra h
    have hl : Light f E := ⟨w, ⟨d, (mem_inter.mp hmeet).2⟩, by omega⟩
    have := hsmall hl
    omega
  have hnext : credit f (E \ blocked f E i j) = 1 := by
    apply if_pos
    refine ⟨inj.mono (show (↑(E \ blocked f E i j) : Set A) ⊆ ↑E from
      fun _ h => (mem_sdiff.mp h).1), ?_⟩
    exact light_after f E htwo inj hiw.symm hwj hw
      ⟨d, mem_inter.mpr ⟨(mem_inter.mp hmeet).2, hd⟩⟩
  refine ⟨e, he, i, j, hf, ?_⟩
  have bound := blocked_card f E he hf
  rw [hnext]
  by_cases hl : Light f E
  · have := hsmall hl
    have := credit_le f E
    omega
  · have h0 : credit f E = 0 := if_neg (fun h => hl h.2)
    omega

private lemma match_aux (n : ℕ) :
    ∀ F : Finset A, F.card ≤ n → (∀ e ∈ F, (f e).card = 2) →
    (∀ i, (starAt f F i).card ≤ 3) →
    ∃ M : Finset A, M ⊆ F ∧ (M : Set A).PairwiseDisjoint f ∧
      F.card + credit f F ≤ 4 * M.card := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro F hn htwo hdeg
    by_cases hne : F.Nonempty
    case neg =>
      have hem := not_nonempty_iff_eq_empty.mp hne
      subst F
      have h0 : ¬Light f (∅ : Finset A) := by simp [Light, starAt]
      exact ⟨∅, subset_refl _, by simp, by simp [credit, h0]⟩
    obtain ⟨e, he, i, j, hf, hcost⟩ := pivot f F hne htwo hdeg
    let B := blocked f F i j
    let K := F \ B
    have hb : B ⊆ F := union_subset (filter_subset _ _) (filter_subset _ _)
    have heB : e ∈ B := mem_union_left _ (mem_inter.mp (common f F he hf)).1
    have hkb : K.card + B.card = F.card := card_sdiff_add_card_eq_card hb
    have hpos : 0 < B.card := card_pos.mpr ⟨e, heB⟩
    have hk : K ⊆ F := sdiff_subset
    have hd (x : I) : (starAt f K x).card ≤ 3 :=
      (card_le_card (filter_subset_filter _ hk)).trans (hdeg x)
    obtain ⟨M, hM, hp, hm⟩ := ih K.card (by omega) K le_rfl
      (fun d hd => htwo d (hk hd)) hd
    have hem : e ∉ M := fun h => (mem_sdiff.mp (hM h)).2 heB
    refine ⟨insert e M, insert_subset he (subset_trans hM hk), ?_, ?_⟩
    · rw [coe_insert, Set.pairwiseDisjoint_insert_of_notMem (show e ∉ (M : Set A) from hem)]
      refine ⟨hp, ?_⟩
      intro d hd
      obtain ⟨hdF, hdB⟩ := mem_sdiff.mp (hM hd)
      rw [hf]
      apply Finset.disjoint_left.mpr
      intro w hw hwd
      apply hdB
      rcases mem_insert.mp hw with rfl | hw
      · exact mem_union_left _ (mem_filter.mpr ⟨hdF, hwd⟩)
      · obtain rfl := mem_singleton.mp hw
        exact mem_union_right _ (mem_filter.mpr ⟨hdF, hwd⟩)
    · rw [card_insert_of_notMem hem]
      change B.card + credit f F ≤ 4 + credit f K at hcost
      omega

/-- A matching of size at least one quarter of the edge count. -/
theorem quarter_matching (htwo : ∀ e ∈ E, (f e).card = 2)
    (hdeg : ∀ i, (starAt f E i).card ≤ 3) :
    ∃ M : Finset A, M ⊆ E ∧ (M : Set A).PairwiseDisjoint f ∧ E.card ≤ 4 * M.card := by
  obtain ⟨M, hM, hp, hm⟩ := match_aux f E.card E le_rfl htwo hdeg
  exact ⟨M, hM, hp, by omega⟩

end Wow298.Pairs
