import Wow298.Mixed
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Covering a specified set of open neighbourhoods

The demand set U may omit vertices. We use the mixed transversal inequality
of Gebendorfer, with the original row indices retained. The exception term
counts free endpoints of two-edge paths out of required leaves only when
those endpoints are not already forced.
-/

namespace Wow298.Demands

open Finset SimpleGraph Wow298.Rows

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (U : Finset V)

def leaves : Finset V := U.filter fun x => G.degree x = 1

def twos : Finset V := U.filter fun x => G.degree x = 2

/-- Every demand has a neighbour, and there is no edge with both ends
required leaves (equivalently, no fully required two-vertex component). -/
def Valid : Prop :=
  (∀ x ∈ U, 0 < G.degree x) ∧ ∀ x ∈ leaves G U, ∀ y ∈ leaves G U, ¬G.Adj x y

def pend (x : V) : ℕ := ((leaves G U).filter (G.Adj x)).card

def row (x : V) : Finset V := G.neighborFinset x \ leaves G U

def forced : Finset V := univ.filter fun x => 0 < pend G U x

def arms : Finset V := U.filter fun x => G.degree x = 2 ∧ pend G U x = 1

def partners : Finset V := (arms G U).biUnion (row G U) \ forced G U

/-- The correction set P. -/
def freeEnds : Finset V := partners G U \ U

def initial : Finset V := forced G U ∪ partners G U

def stars : Finset V := U.filter fun x => (row G U x).card = 0

def remaining : Finset V := U.filter fun x =>
  0 < (row G U x).card ∧ ∀ y ∈ initial G U, ¬G.Adj x y

def available : Finset V := univ \ (leaves G U ∪ initial G U)

@[simp] lemma mem_row {x y : V} : y ∈ row G U x ↔ G.Adj x y ∧ y ∉ leaves G U := by
  simp [row]

omit [DecidableEq V] in
@[simp] lemma mem_forced {x : V} : x ∈ forced G U ↔ 0 < pend G U x := by
  simp [forced]

lemma split_degree (x : V) : (row G U x).card + pend G U x = G.degree x := by
  have he : (leaves G U).filter (G.Adj x) = G.neighborFinset x ∩ leaves G U := by
    ext y
    simp only [mem_filter, mem_inter, mem_neighborFinset, and_comm]
  rw [row, pend, he, card_sdiff_add_card_inter, card_neighborFinset_eq_degree]

omit [DecidableEq V] in
lemma sum_pend : ∑ x, pend G U x = (leaves G U).card := by
  simp only [pend, card_eq_sum_ones, sum_filter]
  rw [sum_comm]
  have one : ∀ y ∈ leaves G U, (∑ x, if G.Adj x y then (1 : ℕ) else 0) = 1 := by
    intro y hy
    rw [← sum_filter]
    have he : univ.filter (fun x => G.Adj x y) = G.neighborFinset y := by
      ext x
      simp only [mem_filter, mem_univ, true_and, mem_neighborFinset]
      exact G.adj_comm x y
    rw [he, sum_const]
    simpa using (mem_filter.mp hy).2
  rw [sum_congr rfl one]

omit [DecidableEq V] in
lemma forced_of_leaf {x y : V} (hx : x ∈ leaves G U) (hxy : G.Adj x y) :
    y ∈ forced G U :=
  (mem_forced G U).mpr (card_pos.mpr ⟨x, mem_filter.mpr ⟨hx, hxy.symm⟩⟩)

lemma arm_row {x : V} (hx : x ∈ arms G U) : (row G U x).card = 1 := by
  obtain ⟨_, hd, hp⟩ := mem_filter.mp hx
  have := split_degree G U x
  omega

lemma partners_le : (partners G U).card ≤ (arms G U).card := by
  calc
    _ ≤ ((arms G U).biUnion (row G U)).card := card_le_card sdiff_subset
    _ ≤ ∑ x ∈ arms G U, (row G U x).card := card_biUnion_le
    _ = _ := by
      rw [sum_const_nat (m := 1) (fun _ hx => arm_row G U hx), mul_one]

lemma partner_info {y : V} (hy : y ∈ partners G U) :
    y ∉ forced G U ∧ y ∉ leaves G U ∧ ∃ x ∈ forced G U, G.Adj y x := by
  obtain ⟨him, hnot⟩ := mem_sdiff.mp hy
  obtain ⟨x, hx, hxy⟩ := mem_biUnion.mp him
  obtain ⟨e, hn⟩ := (mem_row G U).mp hxy
  have hp := (mem_filter.mp hx).2.2
  exact ⟨hnot, hn, x, (mem_forced G U).mpr (by omega), e.symm⟩

lemma initial_leaves_disjoint (h : Valid G U) : Disjoint (leaves G U) (initial G U) := by
  apply Finset.disjoint_left.mpr
  intro y hy hi
  rcases mem_union.mp hi with hf | ht
  · obtain ⟨x, hx⟩ := card_pos.mp ((mem_forced G U).mp hf)
    exact h.2 y hy x (mem_filter.mp hx).1 (mem_filter.mp hx).2
  · exact (partner_info G U ht).2.1 hy

lemma hit_arm {x : V} (hx : x ∈ arms G U) : ∃ y ∈ initial G U, G.Adj x y := by
  obtain ⟨y, hy⟩ := card_pos.mp (show 0 < (row G U x).card by rw [arm_row G U hx]; decide)
  refine ⟨y, ?_, ((mem_row G U).mp hy).1⟩
  by_cases hs : y ∈ forced G U
  · exact mem_union_left _ hs
  exact mem_union_right _ (mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨x, hx, hy⟩, hs⟩)

lemma remaining_info (h : Valid G U) {x : V} (hx : x ∈ remaining G U) :
    x ∉ leaves G U ∧ x ∉ arms G U ∧ x ∉ partners G U := by
  obtain ⟨hu, _, hn⟩ := mem_filter.mp hx
  refine ⟨?_, ?_, ?_⟩
  · intro hl
    obtain ⟨y, hxy⟩ := (G.degree_pos_iff_exists_adj x).mp (h.1 x hu)
    exact hn y (mem_union_left _ (forced_of_leaf G U hl hxy)) hxy
  · intro hr
    obtain ⟨y, hy, hxy⟩ := hit_arm G U hr
    exact hn y hy hxy
  · intro ht
    obtain ⟨y, hy, hxy⟩ := (partner_info G U ht).2.2
    exact hn y (mem_union_left _ hy) hxy

/-- Local accounting. Five units per required leaf are charged to its
neighbour. Each required non-leaf supplies one unit, or two in degree two. -/
lemma pay_vertex (h : Valid G U) (x : V) :
    (if x ∈ forced G U then 4 else 0) + (if x ∈ arms G U then 3 else 0) +
    (if x ∈ partners G U ∩ U then 1 else 0) + (if x ∈ stars G U then 6 else 0) +
    (if x ∈ remaining G U then edgeWeight (row G U x).card else 0) ≤
    5 * pend G U x + (if x ∈ U \ leaves G U then 1 else 0) +
    (if x ∈ twos G U then 1 else 0) := by
  have hs := split_degree G U x
  by_cases hu : x ∈ U
  · have hd := h.1 x hu
    have hguard : G.degree x = 1 → pend G U x = 0 := by
      intro hl
      have hmem : x ∈ leaves G U := mem_filter.mpr ⟨hu, hl⟩
      exact card_filter_eq_zero_iff.mpr (h.2 x hmem)
    have hr : x ∈ arms G U ↔ G.degree x = 2 ∧ pend G U x = 1 := by simp [arms, hu]
    have hz : x ∈ stars G U ↔ (row G U x).card = 0 := by simp [stars, hu]
    have ht : x ∈ twos G U ↔ G.degree x = 2 := by simp [twos, hu]
    have hl : x ∈ U \ leaves G U ↔ G.degree x ≠ 1 := by simp [leaves, hu]
    by_cases hj : x ∈ remaining G U
    · obtain ⟨hnl, hnr, hnt⟩ := remaining_info G U h hj
      have he := (mem_filter.mp hj).2.1
      have hd' : G.degree x ≠ 1 := fun he => hnl (mem_filter.mpr ⟨hu, he⟩)
      have hnr' := mt hr.mpr hnr
      have hnz := mt hz.mp (ne_of_gt he)
      simp only [mem_forced, hnr, mem_inter, hnt, false_and, hnz, hj, hl, ht,
        edgeWeight, ↓reduceIte]
      split_ifs <;> omega
    · by_cases hp : x ∈ partners G U
      · obtain ⟨hf, hn, _⟩ := partner_info G U hp
        have hp0 := mt (mem_forced G U).mpr hf
        have hd' : G.degree x ≠ 1 := fun he => hn (mem_filter.mpr ⟨hu, he⟩)
        simp only [hf, hr, mem_inter, hp, hu, hz, hj, hl, ht, true_and, ↓reduceIte]
        split_ifs <;> omega
      · simp only [mem_forced, hr, mem_inter, hp, hz, hj, hl, ht, false_and, ↓reduceIte]
        split_ifs <;> omega
  · simp only [forced, arms, stars, remaining, twos, mem_filter, mem_inter, mem_sdiff,
      mem_univ, hu, false_and, and_false, true_and, ↓reduceIte]
    split_ifs <;> omega

lemma pay_sum (h : Valid G U) :
    4 * (forced G U).card + 3 * (arms G U).card + (partners G U ∩ U).card +
        6 * (stars G U).card + (∑ x ∈ remaining G U, edgeWeight (row G U x).card) ≤
      5 * (leaves G U).card + (U \ leaves G U).card + (twos G U).card := by
  have hsum := sum_le_sum (s := univ) (fun x _ => pay_vertex G U h x)
  simp only [sum_add_distrib, ← mul_sum, sum_pend] at hsum
  simp only [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, smul_eq_mul, mul_one] at hsum
  omega

/-- Only nonempty, unhit rows remain. Truncation to three entries preserves
the original indices, even in the presence of equal neighbourhoods. -/
lemma finish_rows :
    ∃ X : Finset V, (∀ x ∈ remaining G U, ∃ y ∈ X, G.Adj x y) ∧
      6 * X.card ≤ 2 * (available G U).card +
        ∑ x ∈ remaining G U, edgeWeight (row G U x).card := by
  let E := fun x => trimThree (row G U x)
  have hsub : ∀ x ∈ remaining G U, E x ⊆ available G U := by
    intro x hx y hy
    have hrow := (mem_row G U).mp (trimThree_subset _ hy)
    have hn := (mem_filter.mp hx).2.2
    refine mem_sdiff.mpr ⟨mem_univ _, ?_⟩
    intro hbad
    rcases mem_union.mp hbad with hleaf | hi
    · exact hrow.2 hleaf
    · exact hn y hi hrow.1
  have hsize : ∀ x ∈ remaining G U, 1 ≤ (E x).card ∧ (E x).card ≤ 3 := by
    intro x hx
    have := (mem_filter.mp hx).2.1
    rw [show E x = trimThree (row G U x) from rfl, trimThree_card]
    omega
  obtain ⟨X, _, hh, hcost⟩ := mixed_cover (available G U) (remaining G U) E hsub hsize
  refine ⟨X, ?_, ?_⟩
  · intro x hx
    obtain ⟨y, hy, hxy⟩ := hh x hx
    exact ⟨y, hy, ((mem_row G U).mp (trimThree_subset _ hxy)).1⟩
  · have weight (x : V) : edgeWeight (E x).card = edgeWeight (row G U x).card := by
      dsimp only [E]
      rw [trimThree_card]
      unfold edgeWeight
      split_ifs <;> omega
    simpa only [potential, price, weight] using hcost

/-- A demand with no remaining neighbour can use one of its original
neighbours. This includes the centre of a fully required star. -/
lemma finish_stars (h : Valid G U) :
    ∃ Y : Finset V, (∀ x ∈ stars G U, ∃ y ∈ Y, G.Adj x y) ∧ Y.card ≤ (stars G U).card := by
  have hex : ∀ x : stars G U, ∃ y, G.Adj x.val y := fun x =>
    (G.degree_pos_iff_exists_adj x.val).mp (h.1 x.val (mem_filter.mp x.property).1)
  choose f hf using hex
  refine ⟨(stars G U).attach.image f, ?_, card_image_le.trans (le_of_eq card_attach)⟩
  intro x hx
  let u : stars G U := ⟨x, hx⟩
  exact ⟨f u, mem_image_of_mem f (mem_attach _ u), hf u⟩

/-- Degree bound for arbitrary specified demands. Its correction counts
*distinct* free endpoints, excluding all already forced vertices. -/
theorem partial_bound (h : Valid G U) :
    ∃ D : Finset V, (∀ x ∈ U, ∃ y ∈ D, G.Adj x y) ∧
      6 * D.card ≤ 2 * Fintype.card V + U.card + 2 * (leaves G U).card +
        (twos G U).card + (freeEnds G U).card := by
  classical
  obtain ⟨X, hx, hcx⟩ := finish_rows G U
  obtain ⟨Y, hy, hcy⟩ := finish_stars G U h
  refine ⟨initial G U ∪ X ∪ Y, ?_, ?_⟩
  · intro x hu
    by_cases hi : ∃ y ∈ initial G U, G.Adj x y
    · obtain ⟨y, hmem, he⟩ := hi
      exact ⟨y, mem_union_left _ (mem_union_left _ hmem), he⟩
    by_cases hz : (row G U x).card = 0
    · obtain ⟨y, hmem, he⟩ := hy x (mem_filter.mpr ⟨hu, hz⟩)
      exact ⟨y, mem_union_right _ hmem, he⟩
    have hr : x ∈ remaining G U := mem_filter.mpr
      ⟨hu, Nat.pos_of_ne_zero hz, fun y hmem he => hi ⟨y, hmem, he⟩⟩
    obtain ⟨y, hmem, he⟩ := hx x hr
    exact ⟨y, mem_union_left _ (mem_union_right _ hmem), he⟩
  · have h1 := card_union_le (initial G U) X
    have h2 := card_union_le (initial G U ∪ X) Y
    have hI : (initial G U).card = (forced G U).card + (partners G U).card :=
      card_union_of_disjoint disjoint_sdiff
    have hA : (available G U).card + ((leaves G U).card + (initial G U).card) =
        Fintype.card V := by
      rw [← card_union_of_disjoint (initial_leaves_disjoint G U h), available,
        card_sdiff_add_card_eq_card (subset_univ _), card_univ]
    have hL : (U \ leaves G U).card + (leaves G U).card = U.card :=
      card_sdiff_add_card_eq_card (filter_subset _ _)
    have hT := partners_le G U
    have hfree := card_sdiff_add_card_inter (partners G U) U
    have hp := pay_sum G U h
    unfold freeEnds
    omega

/-- A weaker form with no correction term to compute. -/
theorem profile_bound (h : Valid G U) :
    ∃ D : Finset V, (∀ x ∈ U, ∃ y ∈ D, G.Adj x y) ∧
      6 * D.card ≤ 3 * Fintype.card V + 2 * (leaves G U).card + (twos G U).card := by
  obtain ⟨D, hd, hb⟩ := partial_bound G U h
  have hsub : freeEnds G U ⊆ univ \ U := sdiff_subset_sdiff (subset_univ _) (subset_refl _)
  have hh := card_le_card hsub
  have ha := card_sdiff_add_card_eq_card (subset_univ U)
  rw [card_univ] at ha
  exact ⟨D, hd, by omega⟩

end Wow298.Demands
