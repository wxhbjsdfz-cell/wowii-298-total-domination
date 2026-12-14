import Wow298.Repair

/-!
# Cyclic seeds

On the vertices in cyclic order use 0011 periodically. The number of
possible failures at the join is 0, 1, 2, 1 in residue classes 0, 1, 2,
3 modulo 4, respectively. Extra edges impose no restriction.
-/

namespace Wow298

open Finset SimpleGraph

variable {V : Type*} (G : SimpleGraph V)

/-- The successor of i on 0, ..., n-1, with wraparound. -/
def nextIndex (n i : ℕ) : ℕ := if i + 1 = n then 0 else i + 1

/-- Simple cycle, as an injective listing on the first n indices.
No requirement is placed on nonconsecutive pairs of vertices. -/
def HasCycle (n : ℕ) : Prop :=
  3 ≤ n ∧ ∃ p : ℕ → V,
    (∀ i j, i < n → j < n → p i = p j → i = j) ∧
    (∀ i < n, G.Adj (p i) (p (nextIndex n i)))

def cycleCost (n : ℕ) : ℕ := if n % 4 = 0 then 0 else if n % 4 = 2 then 2 else 1

private def previous (n i : ℕ) := if i = 0 then n - 1 else i - 1

private lemma around {n i : ℕ} (hn : 3 ≤ n) (hi : i < n) :
    previous n i < n ∧ nextIndex n i < n ∧ previous n i ≠ nextIndex n i ∧
    nextIndex n (previous n i) = i := by
  unfold previous nextIndex
  split_ifs <;> omega

private lemma alternate {n i : ℕ} (hn : 3 ≤ n) (hi : i < n) (h2 : n % 4 ≠ 2)
    (h1 : n % 4 = 1 → i ≠ 0) (h3 : n % 4 = 3 → i ≠ n - 1) :
    decide (previous n i % 4 < 2) ≠ decide (nextIndex n i % 4 < 2) := by
  unfold previous nextIndex
  split_ifs <;> simp only [ne_eq, decide_eq_decide] <;> omega

variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

/-- The bound on the edge-and-leaf scale, refined by the cycle length. -/
theorem cycle_bound (hG : G.Connected) (hn : 2 ≤ Fintype.card V)
    {n : ℕ} (cy : HasCycle G n) :
    2 * G.totalDominationNumber ≤ G.edgeFinset.card + (leaves G).card + cycleCost n := by
  classical
  by_cases h2 : n % 4 = 2
  · simpa [cycleCost, h2] using edge_bound G hG hn
  obtain ⟨hlen, p, hinj, hadj⟩ := cy
  let S := (range n).image p
  let c := fun v => decide (∃ i < n, p i = v ∧ i % 4 < 2)
  let B : Finset V := if n % 4 = 0 then ∅ else
    if n % 4 = 1 then {p 0} else {p (n - 1)}
  have hb : B.card = cycleCost n := by
    unfold B cycleCost
    split_ifs <;> simp_all only [card_empty, card_singleton]
  have hc (i : ℕ) (hi : i < n) : c (p i) = decide (i % 4 < 2) := by
    unfold c
    apply decide_eq_decide.mpr
    constructor
    · rintro ⟨j, hj, he, hm⟩
      rwa [← hinj j i hj hi he]
    · exact fun hm => ⟨i, hi, rfl, hm⟩
  have hs {i : ℕ} (hi : i < n) : p i ∈ S := mem_image_of_mem p (mem_range.mpr hi)
  have hprev (i : ℕ) (hi : i < n) : G.Adj (p i) (p (previous n i)) := by
    obtain ⟨hl, _, _, he⟩ := around hlen hi
    have h := hadj (previous n i) hl
    rw [he] at h
    exact h.symm
  have he : S.card ≤ edgesIn G S := by
    have htwo : ∀ x ∈ S, 2 ≤ inside G S x := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
      have hil := mem_range.mp hi
      obtain ⟨hl, hr, hne, _⟩ := around hlen hil
      apply one_lt_card.mpr
      exact ⟨_, mem_filter.mpr ⟨hs hl, hprev i hil⟩, _, mem_filter.mpr ⟨hs hr, hadj i hil⟩,
        fun h => hne (hinj _ _ hl hr h)⟩
    have hsum : (∑ _x ∈ S, (2 : ℕ)) ≤ ∑ x ∈ S, inside G S x := sum_le_sum htwo
    simp only [sum_const, smul_eq_mul] at hsum
    unfold edgesIn
    omega
  have ready : Ready G S B c := by
    refine ⟨p 0, ?_⟩
    intro x hx hxb _
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    have hil := mem_range.mp hi
    obtain ⟨hl, hr, _, _⟩ := around hlen hil
    left
    apply both_of_ne G (hs hl) (hs hr) (hprev i hil) (hadj i hil)
    rw [hc _ hl, hc _ hr]
    apply alternate hlen hil h2
    · rintro h rfl
      exact hxb (by simp [B, h])
    · rintro h rfl
      exact hxb (by simp [B, h])
  have final := bound_from_seed G hG hn S B c ⟨p 0, hs (by omega)⟩ ready
  omega

omit [DecidableEq V] [Fintype V] [DecidableRel G.Adj] in
/-- A four-cycle in the tuple notation of Written on the Wall II. -/
lemma hasCycle_four {a b c d : V}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (eab : G.Adj a b) (ebc : G.Adj b c) (ecd : G.Adj c d) (eda : G.Adj d a) :
    HasCycle G 4 := by
  let p : ℕ → V := fun i => if i = 0 then a else if i = 1 then b else if i = 2 then c else d
  refine ⟨by decide, p, ?_, ?_⟩
  · intro i j hi hj
    interval_cases i <;> interval_cases j <;>
      simp [p, hab, hac, had, hbc, hbd, hcd, Ne.symm hab, Ne.symm hac, Ne.symm had,
        Ne.symm hbc, Ne.symm hbd, Ne.symm hcd]
  · intro i hi
    interval_cases i <;> simp [p, nextIndex, eab, ebc, ecd, eda]

end Wow298
