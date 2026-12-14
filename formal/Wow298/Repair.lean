import Wow298.Extension

/-!
# Repairing two colour classes

A vertex can miss at most one colour. Copy a neighbour of each vertex
missing colour b into the b-class. This gives two total dominating sets
and charges at most one unit for each defective vertex.
-/

namespace Wow298
open Finset SimpleGraph

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

def paint (c : V → Bool) (b : Bool) : Finset V := univ.filter fun v => c v = b

open scoped Classical in
noncomputable def miss (c : V → Bool) (b : Bool) : Finset V :=
  univ.filter fun x => ¬ ∃ y, G.Adj x y ∧ c y = b

@[simp] lemma mem_miss {c : V → Bool} {b : Bool} {x : V} :
    x ∈ miss G c b ↔ ¬ ∃ y, G.Adj x y ∧ c y = b := by
  classical
  simp [miss]

lemma paint_sum (c : V → Bool) : (paint c false).card + (paint c true).card = Fintype.card V := by
  have h : univ.filter (fun x => ¬ c x = false) = paint c true := by
    ext x
    cases hc : c x <;> simp [paint, hc]
  simpa only [paint, card_univ, h] using
    (card_filter_add_card_filter_not (s := univ) (fun x => c x = false))

variable [DecidableEq V]

lemma repair (hpos : ∀ x, ∃ y, G.Adj x y) (c : V → Bool) (b : Bool) :
    G.totalDominationNumber ≤ (paint c b).card + (miss G c b).card := by
  classical
  choose f hf using hpos
  let D := paint c b ∪ (miss G c b).image f
  have hD : G.IsTotalDominating (D : Set V) := by
    intro x
    by_cases hx : ∃ y, G.Adj x y ∧ c y = b
    · obtain ⟨y, hxy, hy⟩ := hx
      exact ⟨y, mem_union_left _ (mem_filter.mpr ⟨mem_univ _, hy⟩), hxy⟩
    · exact ⟨f x, mem_union_right _ (mem_image_of_mem f ((mem_miss G).mpr hx)), hf x⟩
  have upper := card_union_le (paint c b) ((miss G c b).image f)
  exact (totalDominationNumber_le_card G D hD).trans
    (upper.trans (Nat.add_le_add_left card_image_le _))

variable [DecidableRel G.Adj]

lemma miss_sum (hpos : ∀ x, ∃ y, G.Adj x y) (B : Finset V) (c : V → Bool)
    (good : ∀ x, x ∉ B → G.degree x ≠ 1 → Both G univ c x) :
    (miss G c false).card + (miss G c true).card ≤ B.card + (leaves G).card := by
  have hd : Disjoint (miss G c false) (miss G c true) := by
    apply Finset.disjoint_left.mpr
    intro x hf ht
    obtain ⟨y, hxy⟩ := hpos x
    cases h : c y with
    | false => exact (mem_miss G).mp hf ⟨y, hxy, h⟩
    | true  => exact (mem_miss G).mp ht ⟨y, hxy, h⟩
  have hs (b : Bool) : miss G c b ⊆ B ∪ leaves G := by
    intro x hx
    by_contra h
    rw [mem_union, mem_leaves, not_or] at h
    obtain ⟨y, _, hxy, hy⟩ := good x h.1 h.2 b
    exact (mem_miss G).mp hx ⟨y, hxy, hy⟩
  rw [← card_union_of_disjoint hd]
  exact (card_le_card (union_subset (hs false) (hs true))).trans (card_union_le _ _)

omit [DecidableEq V] in
lemma exists_neighbor (hG : G.Connected) (hn : 2 ≤ Fintype.card V) (x : V) :
    ∃ y, G.Adj x y := by
  let : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp hn
  have h : 0 < (G.neighborFinset x).card := hG.preconnected.degree_pos_of_nontrivial x
  obtain ⟨y, hy⟩ := card_pos.mp h
  exact ⟨y, (G.mem_neighborFinset x y).mp hy⟩

/-- General bound from any ready seed, with all seed edges retained. -/
theorem bound_from_seed (hG : G.Connected) (hn : 2 ≤ Fintype.card V)
    (S B : Finset V) (c : V → Bool) (hne : S.Nonempty) (hr : Ready G S B c) :
    2 * G.totalDominationNumber + edgesIn G S ≤
      G.edgeFinset.card + (leaves G).card + S.card + B.card := by
  obtain ⟨E, d, good, hcount⟩ := extend_colouring G hG S B c hne hr
  have hpos := exists_neighbor G hG hn
  have hcost := miss_sum G hpos E d good
  have hpartition := paint_sum d
  have hfalse := repair G hpos d false
  have htrue := repair G hpos d true
  omega

/-- In a seed whose every vertex sees both colours, at least as many
edges as vertices have already been paid for. -/
theorem bound_of_both (hG : G.Connected) (hn : 2 ≤ Fintype.card V)
    (S : Finset V) (c : V → Bool) (hne : S.Nonempty) (hc : ∀ x ∈ S, Both G S c x) :
    2 * G.totalDominationNumber ≤ G.edgeFinset.card + (leaves G).card := by
  obtain ⟨z, hz⟩ := hne
  have hr : Ready G S ∅ c := ⟨z, fun x hx _ _ => Or.inl (hc x hx)⟩
  have h := bound_from_seed G hG hn S ∅ c ⟨z, hz⟩ hr
  rw [card_empty] at h
  have he := card_le_edgesIn G hc
  omega

/-- Starting with a single edge and exempting one endpoint costs two units. -/
theorem edge_bound (hG : G.Connected) (hn : 2 ≤ Fintype.card V) :
    2 * G.totalDominationNumber ≤ G.edgeFinset.card + (leaves G).card + 2 := by
  obtain ⟨u⟩ := hG.nonempty
  obtain ⟨v, huv⟩ := exists_neighbor G hG hn u
  let S : Finset V := {u, v}
  have hv : inside G S v = 1 := by
    rw [inside, card_filter, show S = insert u ({v} : Finset V) from rfl,
      sum_insert (by simpa using huv.ne : u ∉ ({v} : Finset V)), sum_singleton]
    simp [huv.symm]
  have hu : inside G S u = 1 := by
    rw [inside, card_filter, show S = insert u ({v} : Finset V) from rfl,
      sum_insert (by simpa using huv.ne : u ∉ ({v} : Finset V)), sum_singleton]
    simp [huv]
  have he : edgesIn G S = 1 := by
    unfold edgesIn
    rw [show S = insert u ({v} : Finset V) from rfl,
      sum_insert (by simpa using huv.ne : u ∉ ({v} : Finset V)), sum_singleton]
    change (inside G S u + inside G S v) / 2 = 1
    rw [hu, hv]
  have hs : S.card = 2 := by simp [S, huv.ne]
  have hr : Ready G S {u} (fun _ => false) := by
    refine ⟨v, ?_⟩
    intro x hx hxb _
    have : x = v := mem_singleton.mp ((mem_insert.mp hx).resolve_left (by simpa using hxb))
    exact Or.inr ⟨this, this.symm ▸ hv⟩
  have h := bound_from_seed G hG hn S {u} (fun _ => false) (by simp [S]) hr
  rw [card_singleton, hs, he] at h
  omega

end Wow298
