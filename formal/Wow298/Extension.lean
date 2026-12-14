import Wow298.Basic

/-!
# Growing a partial two-colouring

A vertex is satisfied if it has neighbours of both colours. We keep a set B
of exceptions and allow one pending vertex outside B. All counts are in
the original graph, except that internal degrees use the growing set S.
-/

namespace Wow298

open Finset SimpleGraph

variable {V : Type*} (G : SimpleGraph V)

/-- Every colour occurs in the open neighbourhood restricted to S. -/
def Both (S : Finset V) (c : V → Bool) (x : V) : Prop :=
  ∀ b, ∃ y ∈ S, G.Adj x y ∧ c y = b

lemma both_of_ne {S : Finset V} {c : V → Bool} {x y z : V}
    (hy : y ∈ S) (hz : z ∈ S) (hxy : G.Adj x y) (hxz : G.Adj x z)
    (hc : c y ≠ c z) : Both G S c x := by
  intro b
  by_cases h : c y = b
  · exact ⟨y, hy, hxy, h⟩
  · refine ⟨z, hz, hxz, ?_⟩
    cases eb : b <;> cases ey : c y <;> cases ez : c z <;> simp_all

variable [DecidableRel G.Adj]

/-- Number of neighbours of v that are already in S. -/
def inside (S : Finset V) (v : V) : ℕ := (S.filter (G.Adj v)).card

/-- Number of edges with both endpoints in S. -/
def edgesIn (S : Finset V) : ℕ := (∑ x ∈ S, inside G S x) / 2

lemma two_le_inside {S : Finset V} {c : V → Bool} {x : V} (h : Both G S c x) :
    2 ≤ inside G S x := by
  obtain ⟨y, hy, hxy, hcy⟩ := h false
  obtain ⟨z, hz, hxz, hcz⟩ := h true
  apply one_lt_card.mpr
  refine ⟨y, mem_filter.mpr ⟨hy, hxy⟩, z, mem_filter.mpr ⟨hz, hxz⟩, ?_⟩
  rintro rfl
  simp_all

lemma card_le_edgesIn {S : Finset V} {c : V → Bool} (h : ∀ x ∈ S, Both G S c x) :
    S.card ≤ edgesIn G S := by
  have hsum : (∑ _x ∈ S, (2 : ℕ)) ≤ ∑ x ∈ S, inside G S x :=
    sum_le_sum fun x hx => two_le_inside G (h x hx)
  simp only [sum_const, smul_eq_mul] at hsum
  unfold edgesIn
  omega

variable [DecidableEq V]

lemma mass_insert (S : Finset V) (v : V) (hv : v ∉ S) :
    (∑ x ∈ insert v S, inside G (insert v S) x) =
      (∑ x ∈ S, inside G S x) + 2 * inside G S v := by
  have step (x : V) :
      inside G (insert v S) x = inside G S x + if G.Adj v x then 1 else 0 := by
    unfold inside
    rw [filter_insert]
    have hnot : v ∉ S.filter (G.Adj x) := fun h => hv (mem_filter.mp h).1
    by_cases hx : G.Adj x v
    · simp [hx, hx.symm, card_insert_of_notMem hnot]
    · have hx' : ¬ G.Adj v x := fun h => hx h.symm
      simp [hx, hx']
  rw [sum_insert hv, step, sum_congr rfl (fun x (_ : x ∈ S) => step x), sum_add_distrib,
    ← card_filter]
  rw [if_neg (show ¬ G.Adj v v from fun h => h.ne rfl), add_zero]
  change inside G S v + ((∑ x ∈ S, inside G S x) + inside G S v) = _
  omega

lemma edgesIn_insert (S : Finset V) (v : V) (hv : v ∉ S) :
    edgesIn G (insert v S) = edgesIn G S + inside G S v := by
  unfold edgesIn
  rw [mass_insert G S v hv]
  omega

lemma twice_edgesIn (S : Finset V) : ∑ x ∈ S, inside G S x = 2 * edgesIn G S := by
  induction S using Finset.induction_on with
  | empty => simp [edgesIn]
  | @insert v S hv ih =>
    rw [mass_insert G S v hv, edgesIn_insert G S v hv, ih]
    omega

variable [Fintype V]

omit [DecidableEq V] in
lemma inside_univ (x : V) : inside G univ x = G.degree x := by
  rw [inside, ← G.neighborFinset_eq_filter, card_neighborFinset_eq_degree]

omit [DecidableEq V] in
lemma edgesIn_univ : edgesIn G univ = G.edgeFinset.card := by
  simp only [edgesIn, inside_univ, G.sum_degrees_eq_twice_card_edges]
  omega

/-- Outside B, all non-leaves see both colours, with at most one pending
vertex. A pending vertex has exactly one neighbour in S. -/
def Ready (S B : Finset V) (c : V → Bool) : Prop :=
  ∃ z, ∀ x ∈ S, x ∉ B → G.degree x ≠ 1 →
    Both G S c x ∨ (x = z ∧ inside G S x = 1)

omit [DecidableEq V] in
lemma has_outside (S : Finset V) (x : V) (hone : inside G S x = 1)
    (hdeg : G.degree x ≠ 1) : ∃ v ∉ S, G.Adj x v := by
  by_contra! h
  have he : S.filter (G.Adj x) = univ.filter (G.Adj x) := by
    ext v
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨And.right, fun hv => ⟨Classical.byContradiction fun hn => h v hn hv, hv⟩⟩
  apply hdeg
  rw [← inside_univ, inside, ← he]
  exact hone

omit [DecidableEq V] [DecidableRel G.Adj] in
lemma crossing (hG : G.Connected) (S : Finset V) (hne : S.Nonempty) (hS : S ≠ univ) :
    ∃ x ∈ S, ∃ v ∉ S, G.Adj x v := by
  by_contra! h
  exact hS (closed_set_eq_univ G hG.preconnected S hne
    (fun x hx v hxv => Classical.byContradiction fun hn => h x hx v hn hxv))

/-- Resolve the pending vertex first. If there is none, any crossing edge works. -/
lemma choose_next (hG : G.Connected) (S B : Finset V) (c : V → Bool)
    (hne : S.Nonempty) (hS : S ≠ univ) (hr : Ready G S B c) :
    ∃ v ∉ S, 0 < inside G S v ∧ ∃ c' : V → Bool,
      ∀ x ∈ S, x ∉ B → G.degree x ≠ 1 → Both G (insert v S) c' x := by
  obtain ⟨z, hr⟩ := hr
  by_cases pending : ∃ x ∈ S, x ∉ B ∧ G.degree x ≠ 1 ∧ ¬ Both G S c x
  · obtain ⟨x, hx, hxb, hdeg, hbad⟩ := pending
    obtain ⟨rfl, hone⟩ := (hr x hx hxb hdeg).resolve_left hbad
    obtain ⟨v, hv, hxv⟩ := has_outside G S x hone hdeg
    have hp : 0 < inside G S x := by omega
    obtain ⟨y, hy⟩ := card_pos.mp hp
    obtain ⟨hys, hxy⟩ := mem_filter.mp hy
    let c' : V → Bool := Function.update c v (!c y)
    have old (w : V) (hw : w ∈ S) : c' w = c w :=
      Function.update_of_ne (show w ≠ v from fun e => hv (e ▸ hw)) _ _
    refine ⟨v, hv, card_pos.mpr ⟨x, mem_filter.mpr ⟨hx, hxv.symm⟩⟩, c', ?_⟩
    intro u hu hub hud
    rcases hr u hu hub hud with good | ⟨rfl, _⟩
    · intro b
      obtain ⟨w, hw, huw, hwc⟩ := good b
      exact ⟨w, mem_insert_of_mem hw, huw, (old w hw).trans hwc⟩
    · apply both_of_ne G (mem_insert_of_mem hys) (mem_insert_self _ _) hxy hxv
      rw [old y hys]
      simp [c']
  · obtain ⟨x, hx, v, hv, hxv⟩ := crossing G hG S hne hS
    refine ⟨v, hv, card_pos.mpr ⟨x, mem_filter.mpr ⟨hx, hxv.symm⟩⟩, c, ?_⟩
    intro u hu hub hud b
    have good : Both G S c u := Classical.byContradiction fun h => pending ⟨u, hu, hub, hud, h⟩
    obtain ⟨w, hw, huw, hwc⟩ := good b
    exact ⟨w, mem_insert_of_mem hw, huw, hwc⟩

/-- One more vertex costs one unit. If it is also put in the exceptional
set, its second edge into S pays the extra unit. -/
lemma extend_once (hG : G.Connected) (S B : Finset V) (c : V → Bool)
    (hne : S.Nonempty) (hS : S ≠ univ) (hr : Ready G S B c) :
    ∃ v ∉ S, ∃ B' c', Ready G (insert v S) B' c' ∧
      (insert v S).card + B'.card + edgesIn G S ≤ S.card + B.card + edgesIn G (insert v S) := by
  obtain ⟨v, hv, ht, c', good⟩ := choose_next G hG S B c hne hS hr
  refine ⟨v, hv, ?_⟩
  rw [edgesIn_insert G S v hv, card_insert_of_notMem hv]
  by_cases h : inside G S v = 1
  · refine ⟨B, c', ⟨v, ?_⟩, by omega⟩
    intro x hx hxb hdeg
    rcases mem_insert.mp hx with rfl | hxs
    · right
      refine ⟨rfl, ?_⟩
      rw [inside, filter_insert, if_neg (show ¬G.Adj x x from fun a => a.ne rfl)]
      exact h
    · exact Or.inl (good x hxs hxb hdeg)
  · have hc := card_insert_le v B
    refine ⟨insert v B, c', ⟨v, ?_⟩, by omega⟩
    intro x hx hxb hdeg
    have hne' : x ≠ v := fun e => hxb (mem_insert.mpr (Or.inl e))
    exact Or.inl (good x ((mem_insert.mp hx).resolve_left hne')
      (fun h' => hxb (mem_insert_of_mem h')) hdeg)

/-- Paying each exception at the time it is introduced bounds the number
of exceptions at the end. The inequality also retains surplus seed edges. -/
theorem extend_colouring (hG : G.Connected) (S B : Finset V) (c : V → Bool)
    (hne : S.Nonempty) (hr : Ready G S B c) :
    ∃ (B' : Finset V) (c' : V → Bool),
      (∀ x, x ∉ B' → G.degree x ≠ 1 → Both G univ c' x) ∧
      Fintype.card V + B'.card + edgesIn G S ≤ S.card + B.card + G.edgeFinset.card := by
  suffices aux : ∀ k : ℕ, Fintype.card V ≤ S.card + k →
      ∃ (B' : Finset V) (c' : V → Bool),
        (∀ x, x ∉ B' → G.degree x ≠ 1 → Both G univ c' x) ∧
        Fintype.card V + B'.card + edgesIn G S ≤ S.card + B.card + G.edgeFinset.card from
    aux (Fintype.card V) (by omega)
  intro k
  induction k generalizing S B c with
  | zero =>
    intro hk
    have he := eq_univ_of_card S (by have := card_le_univ S; omega)
    subst S
    refine ⟨B, c, ?_, by rw [edgesIn_univ, card_univ]⟩
    intro x hxb hd
    obtain ⟨z, hz⟩ := hr
    exact (hz x (mem_univ x) hxb hd).resolve_right
      (fun h => hd (by rw [← inside_univ]; exact h.2))
  | succ k ih =>
    intro hk
    by_cases hs : S = univ
    · exact ih S B c hne hr (by simp [hs])
    obtain ⟨v, hv, E, d, hd, hstep⟩ := extend_once G hG S B c hne hs hr
    obtain ⟨B', c', good, hlast⟩ := ih (insert v S) E d (insert_nonempty v S) hd
      (by rw [card_insert_of_notMem hv]; omega)
    exact ⟨B', c', good, by omega⟩

end Wow298
