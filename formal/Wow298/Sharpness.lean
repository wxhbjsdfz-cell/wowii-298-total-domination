import Wow298.Main
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Algebra.Group.Fin.Basic

/-!
# Which single cycle lengths force the stronger bound?

We use Mathlib's non-induced containment relation. All other lengths are
ruled out by the cycle itself. The equality argument uses a perfect matching:
if a total dominating set in a 2-regular graph meets the half-order bound,
every vertex has just one neighbour in it, so its own size is even.
-/

namespace Wow298

open Finset SimpleGraph

variable {V : Type*} (G : SimpleGraph V)

open scoped Fin.NatCast in
lemma of_cycle_copy {n : ℕ} (hn : 3 ≤ n) (h : cycleGraph n ⊑ G) : HasCycle G n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n-3, by omega⟩
  obtain ⟨e⟩ := h
  let p := fun i : ℕ => e.toHom (i : Fin (k + 3))
  refine ⟨hn, p, ?_, ?_⟩
  · intro i j hi hj he
    have heq := congrArg Fin.val (e.injective he)
    simpa only [Fin.val_natCast, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] using heq
  · intro i hi
    apply e.toHom.map_adj
    have step : (nextIndex (k + 3) i : Fin (k + 3)) = (i : Fin (k + 3)) + 1 := by
      rw [← Nat.cast_succ]
      unfold nextIndex
      split_ifs with he
      · rw [show i.succ = k + 3 from he, Nat.cast_zero]
        exact (Fin.natCast_eq_zero.mpr (dvd_refl _)).symm
      · rfl
    rw [step, cycleGraph_adj]
    exact Or.inr (add_sub_cancel_left _ _)

variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

theorem bound_of_cycle_copy (hG : G.Connected) (hv : 3 ≤ Fintype.card V)
    {n : ℕ} (hn : 3 ≤ n) (hc : cycleGraph n ⊑ G) (h4 : 4 ∣ n) :
    G.totalDominationNumber ≤ G.annihilationNumber :=
  four_multiple G hG hv (of_cycle_copy G hn hc) h4

private lemma sum_of_twos (M : Multiset ℕ) (h : ∀ x ∈ M, x = 2) : M.sum = 2 * M.card := by
  induction M using Multiset.induction_on with
  | empty => simp
  | @cons a M ih =>
    have ha := h a (Multiset.mem_cons_self _ _)
    have hm := ih (fun x hx => h x (Multiset.mem_cons_of_mem hx))
    rw [Multiset.sum_cons, Multiset.card_cons, hm, ha]
    omega

omit [DecidableEq V] in
/-- In every two-regular graph, the budget buys precisely half the
vertices, rounded down. -/
lemma regular_budget (hreg : ∀ v, G.degree v = 2) :
    G.annihilationNumber = Fintype.card V / 2 := by
  have hm : G.edgeFinset.card = Fintype.card V := by
    have hh := G.sum_degrees_eq_twice_card_edges
    rw [sum_const_nat (m := 2) (fun x _ => hreg x), card_univ] at hh
    omega
  apply le_antisymm
  · apply Finset.sup_le
    intro M hM
    rw [mem_filter, mem_Iic] at hM
    have hh : ∀ x ∈ M, x = 2 := by
      intro x hx
      obtain ⟨v, _, rfl⟩ := Multiset.mem_map.mp (Multiset.subset_of_le hM.1 hx)
      exact hreg v
    have hs := sum_of_twos M hh
    omega
  · obtain ⟨A, _, ha⟩ := exists_subset_card_eq
      (show Fintype.card V / 2 ≤ (univ : Finset V).card by rw [card_univ]; omega)
    rw [← ha]
    exact card_le_annihilationNumber G A
      (by rw [sum_const_nat (m := 2) (fun x _ => hreg x)]; omega)

private lemma regular_count (hreg : ∀ v, G.degree v = 2) (D : Finset V) :
    ∑ x, inside G D x = 2 * D.card := by
  let N := fun y => G.neighborFinset y
  have h : ∀ x, inside G D x = (Rows.incid D N x).card := by
    intro x
    unfold inside Rows.incid
    congr 1
    apply filter_congr
    intro y _
    rw [show N y = G.neighborFinset y from rfl, mem_neighborFinset]
    exact G.adj_comm x y
  simp_rw [h]
  rw [Rows.count univ D N (fun _ _ => subset_univ _),
      sum_const_nat (f := fun i => (N i).card) (m := 2) (fun x _ => hreg x), Nat.mul_comm]

/-- If a two-regular graph has a total dominating set of size at most
half its order, its order is divisible by four. -/
theorem regular_obstruction (hreg : ∀ v, G.degree v = 2)
    (h : G.totalDominationNumber ≤ G.annihilationNumber) : 4 ∣ Fintype.card V := by
  have hex : {n | ∃ D : Finset V, G.IsTotalNDominatingSet n D}.Nonempty := by
    refine ⟨univ.card, univ, ⟨?_, rfl⟩⟩
    intro x
    obtain ⟨y, hy⟩ := (G.degree_pos_iff_exists_adj x).mp (by rw [hreg]; decide)
    exact ⟨y, mem_univ _, hy⟩
  obtain ⟨D, hd, hcard⟩ := Nat.sInf_mem hex
  change D.card = G.totalDominationNumber at hcard
  have hp : ∀ v ∈ univ, 1 ≤ inside G D v := by
    intro v _
    obtain ⟨w, hw, he⟩ := hd v
    exact card_pos.mpr ⟨w, mem_filter.mpr ⟨hw, he⟩⟩
  have hh := regular_count G hreg D
  rw [regular_budget G hreg] at h
  have hone (v : V) : inside G D v = 1 := by
    by_contra hne
    have hlt : 1 < inside G D v := by have := hp v (mem_univ _); omega
    have hs := sum_lt_sum hp ⟨v, mem_univ _, hlt⟩
    rw [hh, sum_const_nat (m := 1) (fun _ _ => rfl), card_univ, mul_one] at hs
    omega
  have hfull := twice_edgesIn G D
  rw [sum_const_nat (m := 1) (fun x _ => hone x), mul_one] at hfull
  rw [sum_const_nat (m := 1) (fun x _ => hone x), card_univ, mul_one] at hh
  exact ⟨edgesIn G D, by omega⟩

/-- Every excluded length supplies its own sharp example. -/
theorem cycle_sharp {n : ℕ} (hn : 3 ≤ n) (h4 : ¬ 4 ∣ n) :
    (cycleGraph n).totalDominationNumber = (cycleGraph n).annihilationNumber + 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n-3, by omega⟩
  have hconn : (cycleGraph (k + 3)).Connected := cycleGraph_connected
  have hu := universal _ hconn (by simp)
  have hnot : ¬ (cycleGraph (k+3)).totalDominationNumber ≤
      (cycleGraph (k+3)).annihilationNumber := by
    intro h
    have := regular_obstruction _ (fun _ => cycleGraph_degree_three_le) h
    rw [Fintype.card_fin] at this
    exact h4 this
  omega

/-- Exact classification using Mathlib's usual non-induced containment.
The forward bound is universe-polymorphic in bound_of_cycle_copy. -/
theorem cycle_length_iff {n : ℕ} (hn : 3 ≤ n) :
    (∀ (W : Type) [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj],
      H.Connected → 3 ≤ Fintype.card W → cycleGraph n ⊑ H →
      H.totalDominationNumber ≤ H.annihilationNumber) ↔ 4 ∣ n := by
  constructor
  · intro h
    by_contra h4
    have hconn : (cycleGraph n).Connected := by
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n-1, by omega⟩
      exact cycleGraph_connected
    have hle := h (Fin n) (cycleGraph n) hconn (by simpa) IsContained.rfl
    have hbad := cycle_sharp hn h4
    omega
  · intro h4 W _ _ H _ hc hv hsub
    exact bound_of_cycle_copy H hc hv hn hsub h4

end Wow298
