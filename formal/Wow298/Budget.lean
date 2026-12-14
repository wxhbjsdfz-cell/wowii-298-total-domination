import Wow298.Demands
import Wow298.Basic

/-!
# The degree budget

We compare the k cheapest vertices with their complement, using the
largest degree bought as a threshold. This gives the budget implication
without rounding intermediate averages.
-/

namespace Wow298

open Finset SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj]

/-- Number of vertices of degree two, expressed as a finite set. -/
def twos : Finset V := univ.filter fun v => G.degree v = 2

/-- The numerator of the full-demand degree estimate. -/
def weight : ℕ := 3 * Fintype.card V + 2 * (leaves G).card + (twos G).card

lemma all_valid (hG : G.Connected) (hn : 3 ≤ Fintype.card V) :
    Demands.Valid G univ := by
  let : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  exact ⟨fun x _ => hG.preconnected.degree_pos_of_nontrivial x,
    fun _ hx _ hy => leaves_not_adjacent G hG.preconnected hn hx hy⟩

/-- Specialization of the partial estimate to all vertices. -/
lemma full_bound (hG : G.Connected) (hn : 3 ≤ Fintype.card V) :
    6 * G.totalDominationNumber ≤ weight G := by
  obtain ⟨D, hd, hb⟩ := Demands.profile_bound G univ (all_valid G hG hn)
  have htd : G.IsTotalDominating (D : Set V) := fun x => hd x (mem_univ _)
  exact (Nat.mul_le_mul_left 6 (totalDominationNumber_le_card G D htd)).trans hb

lemma pendant_budget (h : Demands.Valid G univ) : (leaves G).card ≤ G.edgeFinset.card := by
  have hl (v : V) (hv : v ∈ leaves G) : Demands.pend G univ v = 0 :=
    card_filter_eq_zero_iff.mpr (h.2 v hv)
  have hp : ∀ v ∈ univ, (if v ∈ leaves G then 1 else 0) + Demands.pend G univ v ≤
      G.degree v := by
    intro v _
    by_cases hv : v ∈ leaves G
    · rw [if_pos hv, hl v hv, mem_leaves.mp hv]
    · rw [if_neg hv]
      have := Demands.split_degree G univ v
      omega
  have hs := sum_le_sum hp
  rw [sum_add_distrib, sum_boole, filter_mem_eq_inter, univ_inter, Nat.cast_id,
    Demands.sum_pend, G.sum_degrees_eq_twice_card_edges] at hs
  change (leaves G).card + (leaves G).card ≤ 2 * G.edgeFinset.card at hs
  omega

/-- A minimum-cost k-set cannot contain a vertex costlier than one outside. -/
private lemma cheapest {k : ℕ} (hk : k ≤ Fintype.card V) :
    ∃ S : Finset V, S.card = k ∧ ∀ x ∈ S, ∀ y ∉ S, G.degree x ≤ G.degree y := by
  obtain ⟨T, ht, hc⟩ := exists_subset_card_eq (show k ≤ (univ : Finset V).card by simpa)
  obtain ⟨S, hs, hmin⟩ := exists_min_image (powersetCard k univ)
    (fun A : Finset V => ∑ v ∈ A, G.degree v) ⟨T, mem_powersetCard.mpr ⟨ht, hc⟩⟩
  have hs' := (mem_powersetCard.mp hs).2
  refine ⟨S, hs', ?_⟩
  intro x hx y hy
  have he : y ∉ S.erase x := fun h => hy (mem_erase.mp h).2
  have hc' : (insert y (S.erase x)).card = k :=
    (card_insert_of_notMem he).trans ((card_erase_add_one hx).trans hs')
  have h := hmin (insert y (S.erase x)) (mem_powersetCard.mpr ⟨subset_univ _, hc'⟩)
  rw [sum_insert he] at h
  have := sum_erase_add S (fun v => G.degree v) hx
  omega

private def fee (d : ℕ) : ℕ := 3 + (if d = 1 then 2 else 0) + (if d = 2 then 1 else 0)

omit [DecidableEq V] in
private lemma sum_fee : ∑ v, fee (G.degree v) = weight G := by
  simp only [fee, sum_add_distrib, ← sum_filter, sum_const, smul_eq_mul, card_univ,
    weight, leaves, twos]
  omega

/-- When the last purchased degree c is at least three, the degree weight
alone certifies affordability. -/
private lemma large_threshold (S : Finset V) (c : ℕ) (hc : 3 ≤ c)
    (hleft : ∀ x ∈ S, G.degree x ≤ c) (hright : ∀ x ∉ S, c ≤ G.degree x)
    (hk : 6 * S.card ≤ weight G) : ∑ x ∈ S, G.degree x ≤ G.edgeFinset.card := by
  have inside_bound : ∀ x ∈ S, 3 * G.degree x + c * fee (G.degree x) ≤ c * 6 := by
    intro x hx
    have hx' := hleft x hx
    unfold fee
    split_ifs <;> omega
  have outside_bound : ∀ x ∈ Sᶜ, c * fee (G.degree x) ≤ 3 * G.degree x := by
    intro x hx
    have hx' := hright x (mem_compl.mp hx)
    unfold fee
    split_ifs <;> omega
  have hin := sum_le_sum inside_bound
  have hout := sum_le_sum outside_bound
  simp only [sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul] at hin hout
  have hfee := sum_add_sum_compl S (fun v => fee (G.degree v))
  rw [sum_fee] at hfee
  have hdeg := sum_add_sum_compl S (fun v => G.degree v)
  rw [G.sum_degrees_eq_twice_card_edges] at hdeg
  have hcost := Nat.mul_le_mul_left c hk
  rw [← hfee, Nat.mul_add, Nat.mul_comm 6 S.card] at hcost
  omega

/-- If a set of cheapest vertices costs too much and has maximum degree
at most two, it contains every leaf and at least one degree-two vertex. -/
private lemma small_threshold (h : Demands.Valid G univ) (S : Finset V)
    (hord : ∀ x ∈ S, ∀ y ∉ S, G.degree x ≤ G.degree y)
    (hc : ∀ x ∈ S, G.degree x ≤ 2) (hex : G.edgeFinset.card < ∑ x ∈ S, G.degree x) :
    G.edgeFinset.card + (leaves G).card < 2 * S.card ∧
    G.edgeFinset.card < (leaves G).card + 2 * (twos G).card := by
  have hp : ∀ x ∈ S, G.degree x =
      (if x ∈ leaves G then 1 else 0) + (if x ∈ twos G then 2 else 0) := by
    intro x hx
    have hpos := h.1 x (mem_univ x)
    have hhi := hc x hx
    simp only [mem_leaves, twos, mem_filter, mem_univ, true_and]
    split_ifs <;> omega
  rw [sum_congr rfl hp, sum_add_distrib] at hex
  simp only [← sum_filter, filter_mem_eq_inter, sum_const, smul_eq_mul, mul_one] at hex
  have hl := pendant_budget G h
  have hl' : (S ∩ leaves G).card ≤ (leaves G).card := card_le_card inter_subset_right
  have ht : (S ∩ twos G).card ≤ (twos G).card := card_le_card inter_subset_right
  refine ⟨?_, by omega⟩
  obtain ⟨x, hx⟩ := card_pos.mp (show 0 < (S ∩ twos G).card by omega)
  obtain ⟨hxs, hxt⟩ := mem_inter.mp hx
  have hd : G.degree x = 2 := (mem_filter.mp hxt).2
  have hall : leaves G ⊆ S := by
    intro y hy
    by_contra hn
    have := hord x hxs y hn
    have := mem_leaves.mp hy
    omega
  have hdj : Disjoint (leaves G) (S ∩ twos G) := by
    apply Finset.disjoint_left.mpr
    intro y hy hyt
    have h1 := mem_leaves.mp hy
    have h2 : G.degree y = 2 := (mem_filter.mp (mem_inter.mp hyt).2).2
    omega
  have hcount : (leaves G ∪ (S ∩ twos G)).card ≤ S.card :=
    card_le_card (union_subset hall inter_subset_left)
  rw [card_union_of_disjoint hdj] at hcount
  omega

/-- A single test on a candidate k. If the weight permits k but the
degree budget does not, then both strict inequalities on the right hold. -/
theorem budget_test (h : Demands.Valid G univ) {k : ℕ} (hk : 6 * k ≤ weight G) :
    k ≤ G.annihilationNumber ∨
      (G.edgeFinset.card + (leaves G).card < 2 * k ∧
       G.edgeFinset.card < (leaves G).card + 2 * (twos G).card) := by
  have hkn : k ≤ Fintype.card V := by
    have := card_le_univ (leaves G)
    have := card_le_univ (twos G)
    unfold weight at hk
    omega
  obtain ⟨S, hcard, horder⟩ := cheapest G hkn
  subst k
  by_cases affordable : ∑ x ∈ S, G.degree x ≤ G.edgeFinset.card
  · exact Or.inl (card_le_annihilationNumber G S affordable)
  have hne : S.Nonempty := by
    by_contra hem
    rw [not_nonempty_iff_eq_empty.mp hem, sum_empty] at affordable
    omega
  obtain ⟨z, hz, hmax⟩ := exists_max_image S (fun x => G.degree x) hne
  by_cases hc : 3 ≤ G.degree z
  · exact (affordable (large_threshold G S (G.degree z) hc hmax (horder z hz) hk)).elim
  · exact Or.inr (small_threshold G h S horder (fun x hx => (hmax x hx).trans (by omega))
      (lt_of_not_ge affordable))

/-- Thus if total domination exceeds the budget, the next degree is two
and the edge-and-leaf sum is small. -/
theorem budget_cases (hG : G.Connected) (hn : 3 ≤ Fintype.card V) :
    G.totalDominationNumber ≤ G.annihilationNumber ∨
      (G.edgeFinset.card + (leaves G).card ≤ 2 * G.annihilationNumber + 1 ∧
       G.edgeFinset.card < (leaves G).card + 2 * (twos G).card) := by
  by_cases he : G.totalDominationNumber ≤ G.annihilationNumber
  · exact Or.inl he
  have hb := full_bound G hG hn
  have htest := budget_test G (all_valid G hG hn)
    (show 6 * (G.annihilationNumber + 1) ≤ weight G by omega)
  omega

private lemma lower_price (S : Multiset ℕ) (hp : ∀ d ∈ S, 0 < d) :
    2 * S.card ≤ S.sum + (S.filter (· = 1)).card := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons d S ih =>
    have hd := hp d (by simp)
    have ht := ih (fun a ha => hp a (Multiset.mem_cons_of_mem ha))
    by_cases h : d = 1 <;>
      simp only [Multiset.card_cons, Multiset.sum_cons, Multiset.filter_cons, h,
        if_true, if_false, Multiset.card_add, Multiset.card_singleton, Multiset.card_zero] <;>
      omega

/-- An affordable submultiset saves at most one unit per leaf over price two. -/
theorem annihilation_upper (hG : G.Connected) (hn : 3 ≤ Fintype.card V) :
    2 * G.annihilationNumber ≤ G.edgeFinset.card + (leaves G).card := by
  rw [Nat.mul_comm, ← Nat.le_div_iff_mul_le (by decide : 0 < 2)]
  apply Finset.sup_le
  intro S hs
  rw [mem_filter, mem_Iic] at hs
  have hpos : ∀ d ∈ S, 0 < d := by
    intro d hd
    obtain ⟨v, _, rfl⟩ := Multiset.mem_map.mp (Multiset.mem_of_le hs.1 hd)
    exact (all_valid G hG hn).1 v (mem_univ v)
  have hl := Multiset.card_le_card (Multiset.filter_le_filter (· = 1) hs.1)
  rw [degreeMultiset, Multiset.filter_map, Multiset.card_map] at hl
  change (S.filter (· = 1)).card ≤ (leaves G).card at hl
  have := lower_price S hpos
  omega

/-- Testing the annihilation bound is equivalent to testing the edge-and-leaf
bound. This equivalence only uses the degree profile, not the cyclic seed. -/
theorem edge_leaf_iff (hG : G.Connected) (hn : 3 ≤ Fintype.card V) :
    G.totalDominationNumber ≤ G.annihilationNumber ↔
      2 * G.totalDominationNumber ≤ G.edgeFinset.card + (leaves G).card := by
  have := annihilation_upper G hG hn
  have := budget_cases G hG hn
  omega

end Wow298
