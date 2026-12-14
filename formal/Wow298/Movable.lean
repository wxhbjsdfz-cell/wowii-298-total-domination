import Wow298.Sharpness

/-!
# Moving a defect

Section 2 of the companion paper. The argument pays for all but one
possible defect with internal edges. If the last defect can be placed
at any requested vertex, a crossing edge or one surplus edge pays for
it as well. In particular every proper connected supergraph of an odd
cycle satisfies the stronger annihilation bound.
-/

namespace Wow298
open Finset SimpleGraph

variable {V : Type*} (G : SimpleGraph V)
variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

/-- A finite seed has a colouring for every choice of x, with at most
k other defects. The hypotheses are given inside the host, so adding
extra edges can only help. In the notation of Lemma 2, k = b - 1. -/
theorem movable_defect (hG : G.Connected) (hn : 3 ≤ Fintype.card V)
    (S : Finset V) (hne : S.Nonempty) (k : ℕ)
    (hpos : ∀ x ∈ S, 0 < inside G S x)
    (hcost : S.card + k ≤ edgesIn G S)
    (hproper : S ≠ univ ∨ S.card + k < edgesIn G S)
    (hmove : ∀ x ∈ S, ∃ (B : Finset V) (c : V → Bool), B.card ≤ k ∧
      ∀ w ∈ S, w ≠ x → w ∉ B → Both G S c w) :
    G.totalDominationNumber ≤ G.annihilationNumber := by
  apply (edge_leaf_iff G hG hn).mpr
  by_cases hmore : S.card + k < edgesIn G S
  · obtain ⟨x, hx⟩ := hne
    obtain ⟨B, c, hB, good⟩ := hmove x hx
    have hr : Ready G S (insert x B) c := by
      refine ⟨x, ?_⟩
      intro w hw hb _
      rw [mem_insert, not_or] at hb
      exact Or.inl (good w hw hb.1 hb.2)
    have := bound_from_seed G hG (by omega) S (insert x B) c ⟨x, hx⟩ hr
    have := card_insert_le x B
    omega
  obtain ⟨x, hx, z, hz, hxz⟩ := crossing G hG S hne (hproper.resolve_right hmore)
  obtain ⟨B, c, hB, good⟩ := hmove x hx
  obtain ⟨y, hy⟩ := card_pos.mp (hpos x hx)
  obtain ⟨hys, hxy⟩ := mem_filter.mp hy
  let d := Function.update c z (!c y)
  have old (v : V) (hv : v ∈ S) : d v = c v :=
    Function.update_of_ne (show v ≠ z from fun e => hz (e ▸ hv)) _ _
  have fixed (w : V) (hw : w ∈ S) (hb : w ∉ B) : Both G (insert z S) d w := by
    by_cases heq : w = x
    · subst w
      apply both_of_ne G (mem_insert_of_mem hys) (mem_insert_self _ _) hxy hxz
      rw [old y hys]
      simp [d]
    intro b
    obtain ⟨v, hv, hwv, hvc⟩ := good w hw heq hb b
    exact ⟨v, mem_insert_of_mem hv, hwv, (old v hv).trans hvc⟩
  have hp : 0 < inside G S z := card_pos.mpr ⟨x, mem_filter.mpr ⟨hx, hxz.symm⟩⟩
  have finish (E : Finset V) (hr : Ready G (insert z S) E d)
      (hE : E.card + 1 ≤ k + inside G S z) :
      2 * G.totalDominationNumber ≤ G.edgeFinset.card + (leaves G).card := by
    have hb := bound_from_seed G hG (by omega) (insert z S) E d (insert_nonempty _ _) hr
    rw [edgesIn_insert G S z hz, card_insert_of_notMem hz] at hb
    omega
  by_cases ht : inside G S z = 1
  · refine finish B ⟨z, ?_⟩ (by omega)
    intro w hw hb _
    rcases mem_insert.mp hw with rfl | h
    · right
      refine ⟨rfl, ?_⟩
      rw [inside, filter_insert, if_neg (show ¬G.Adj w w from fun a => a.ne rfl)]
      exact ht
    exact Or.inl (fixed w h hb)
  · have := card_insert_le z B
    refine finish (insert z B) ⟨z, ?_⟩ (by omega)
    intro w hw hb _
    rw [mem_insert, not_or] at hb
    exact Or.inl (fixed w ((mem_insert.mp hw).resolve_left hb.1) hb.2)

private def predIndex (n i : ℕ) := if i = 0 then n - 1 else i - 1

private lemma step_indices {n i : ℕ} (hn : 3 ≤ n) (hi : i < n) :
    predIndex n i < n ∧ nextIndex n i < n ∧ predIndex n i ≠ nextIndex n i ∧
    nextIndex n (predIndex n i) = i := by
  unfold predIndex nextIndex
  split_ifs <;> omega

/-- Start the cyclic listing at j. -/
private def turn (n j i : ℕ) := if i < j then i + n - j else i - j

private lemma turn_step {n i j : ℕ} (hn : 3 ≤ n) (hi : i < n) (hj : j < n) (hne : i ≠ j) :
    0 < turn n j i ∧ turn n j i < n ∧
    turn n j (predIndex n i) = turn n j i - 1 ∧
    turn n j (nextIndex n i) = nextIndex n (turn n j i) := by
  unfold turn predIndex nextIndex
  split_ifs <;> omega

/-- One of the two phases 0011 or 0110 puts the sole possible failure
at the first vertex, according to the odd residue of the cycle. -/
private def bit (n i : ℕ) := (i + (if n % 4 = 1 then 0 else 1)) % 4 < 2

private lemma split_colours {n i : ℕ} (ho : Odd n) (hp : 0 < i) :
    ¬ (bit n (i-1) ↔ bit n (nextIndex n i)) := by
  obtain ⟨k, hk⟩ := ho
  unfold bit nextIndex
  split_ifs <;> omega


/-- An outside vertex or a chord suffices. The copy need not be induced. -/
theorem proper_odd_cycle (hG : G.Connected) (hn : 3 ≤ Fintype.card V)
    {n : ℕ} (cy : HasCycle G n) (ho : Odd n)
    (hproper : n < Fintype.card V ∨ n < G.edgeFinset.card) :
    G.totalDominationNumber ≤ G.annihilationNumber := by
  classical
  obtain ⟨hlen, p, hinj, hadj⟩ := cy
  let S := (range n).image p
  have hcard : S.card ≤ n := by
    simpa only [card_range] using (card_image_le (s := range n) (f := p))
  have hs {i : ℕ} (hi : i < n) : p i ∈ S := mem_image_of_mem p (mem_range.mpr hi)
  have hprev (i : ℕ) (hi : i < n) : G.Adj (p i) (p (predIndex n i)) := by
    obtain ⟨hl, _, _, he⟩ := step_indices hlen hi
    have h := hadj (predIndex n i) hl
    rw [he] at h
    exact h.symm
  have htwo : ∀ w ∈ S, 2 ≤ inside G S w := by
    intro w hw
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hw
    have hil := mem_range.mp hi
    obtain ⟨hl, hr, hne, _⟩ := step_indices hlen hil
    apply one_lt_card.mpr
    exact ⟨_, mem_filter.mpr ⟨hs hl, hprev i hil⟩, _, mem_filter.mpr ⟨hs hr, hadj i hil⟩,
      fun h => hne (hinj _ _ hl hr h)⟩
  apply movable_defect G hG hn S ⟨p 0, hs (by omega)⟩ 0
  · exact fun w hw => lt_of_lt_of_le (by decide : 0 < 2) (htwo w hw)
  · have hsum : (∑ _x ∈ S, (2 : ℕ)) ≤ ∑ x ∈ S, inside G S x := sum_le_sum htwo
    simp only [sum_const, smul_eq_mul] at hsum
    unfold edgesIn
    omega
  · by_cases he : S = univ
    · right
      rw [he, edgesIn_univ, card_univ]
      rw [he, card_univ] at hcard
      omega
    exact Or.inl he
  · intro x hx
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hx
    have hjl := mem_range.mp hj
    let c := fun v => decide (∃ i < n, p i = v ∧ bit n (turn n j i))
    have hc (i : ℕ) (hi : i < n) : c (p i) = decide (bit n (turn n j i)) := by
      unfold c
      apply decide_eq_decide.mpr
      constructor
      · rintro ⟨a, ha, he, hm⟩
        rwa [← hinj a i ha hi he]
      · exact fun hm => ⟨i, hi, rfl, hm⟩
    refine ⟨∅, c, by simp, ?_⟩
    intro w hw hne _
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hw
    have hil := mem_range.mp hi
    obtain ⟨hl, hr, _, _⟩ := step_indices hlen hil
    obtain ⟨hpos, _, hleft, hright⟩ :=
      turn_step hlen hil hjl (show i ≠ j from fun he => hne (he ▸ rfl))
    apply both_of_ne G (hs hl) (hs hr) (hprev i hil) (hadj i hil)
    rw [hc _ hl, hc _ hr]
    simp only [ne_eq, decide_eq_decide, hleft, hright]
    exact split_colours ho hpos

/-- A copy of an odd cycle forces the stronger bound unless it uses
all vertices and all edges. Both tests are just cardinalities. -/
theorem odd_cycle_exception_iff (hG : G.Connected) (hn : 3 ≤ Fintype.card V)
    {n : ℕ} (hlen : 3 ≤ n) (hc : cycleGraph n ⊑ G) (ho : Odd n) :
    G.totalDominationNumber = G.annihilationNumber + 1 ↔
      Fintype.card V = n ∧ G.edgeFinset.card = n := by
  obtain ⟨_, p, hinj, hadj⟩ := of_cycle_copy G hlen hc
  let S := (range n).image p
  have hcard : S.card = n := by
    rw [show S = (range n).image p from rfl, card_image_of_injOn, card_range]
    exact fun i hi j hj => hinj i j (mem_range.mp hi) (mem_range.mp hj)
  have hle := card_le_univ S
  have hmin (he : Fintype.card V = n) (x : V) : 2 ≤ G.degree x := by
    have hu : S = univ := eq_univ_of_card S (by omega)
    have hx : x ∈ S := hu.symm ▸ mem_univ x
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    have hil := mem_range.mp hi
    obtain ⟨hl, hr, hne, heq⟩ := step_indices hlen hil
    have h := hadj (predIndex n i) hl
    rw [heq] at h
    rw [← card_neighborFinset_eq_degree]
    apply one_lt_card.mpr
    exact ⟨_, (G.mem_neighborFinset _ _).mpr h.symm,
      _, (G.mem_neighborFinset _ _).mpr (hadj i hil), fun h => hne (hinj _ _ hl hr h)⟩
  have hh := G.sum_degrees_eq_twice_card_edges
  constructor
  · intro h
    have hs : ¬(n < Fintype.card V ∨ n < G.edgeFinset.card) := by
      intro more
      have := proper_odd_cycle G hG hn (of_cycle_copy G hlen hc) ho more
      omega
    have he : Fintype.card V = n := by omega
    have hsum : (∑ _x : V, (2 : ℕ)) ≤ ∑ x, G.degree x := sum_le_sum fun x _ => hmin he x
    simp only [sum_const, smul_eq_mul, card_univ] at hsum
    exact ⟨he, by omega⟩
  · rintro ⟨he, hm⟩
    have hreg (x : V) : G.degree x = 2 := by
      by_contra h
      have hlt : (∑ _x : V, (2 : ℕ)) < ∑ x, G.degree x :=
        sum_lt_sum (fun y _ => hmin he y) ⟨x, mem_univ _, by have := hmin he x; omega⟩
      simp only [sum_const, smul_eq_mul, card_univ] at hlt
      omega
    have hnot : ¬ G.totalDominationNumber ≤ G.annihilationNumber := by
      intro ha
      obtain ⟨k, hk⟩ := regular_obstruction G hreg ha
      obtain ⟨b, hb⟩ := ho
      omega
    have := universal G hG hn
    omega

/-- In particular a triangle suffices in any connected graph of
order at least four. -/
theorem bound_of_triangle (hG : G.Connected) (hn : 4 ≤ Fintype.card V)
    {x y z : V} (hxy : G.Adj x y) (hyz : G.Adj y z) (hzx : G.Adj z x) :
    G.totalDominationNumber ≤ G.annihilationNumber := by
  let p := fun i : ℕ => if i = 0 then x else if i = 1 then y else z
  have cy : HasCycle G 3 := by
    refine ⟨by decide, p, ?_, ?_⟩
    · intro i j hi hj
      interval_cases i <;> interval_cases j <;>
        simp [p, hxy.ne, hxy.symm.ne, hyz.ne, hyz.symm.ne, hzx.ne, hzx.symm.ne]
    · intro i hi
      interval_cases i <;> simp [p, nextIndex, hxy, hyz, hzx]
  exact proper_odd_cycle G hG (by omega) cy ⟨1, rfl⟩ (Or.inl hn)

end Wow298
