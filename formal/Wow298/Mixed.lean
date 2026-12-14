import Wow298.Triples

/-!
# Gebendorfer's mixed transversal lemma

We give a direct induction on the ground set. In the two-element case we
orient by the total incident price. A row that survives and shrinks pays
one extra unit, bounded by the price at the unselected endpoint minus two.
See J. J. Gebendorfer, A mixed transversal bound and the total-domination–
annihilation conjecture (11 October 2026), Lemma 2.
-/

namespace Wow298.Rows

open Finset

variable {V I : Type*} [DecidableEq V]

def edgeWeight (d : ℕ) : ℕ := if d = 1 then 4 else if d = 2 then 2 else 1

def price (N : I → Finset V) (i : I) : ℕ := edgeWeight (N i).card

def load (J : Finset I) (N : I → Finset V) (v : V) : ℕ := ∑ i ∈ incid J N v, price N i

def potential (Q : Finset V) (J : Finset I) (N : I → Finset V) : ℕ :=
  2 * Q.card + ∑ i ∈ J, price N i

omit [DecidableEq V] in
lemma price_pos (N : I → Finset V) (i : I) : 1 ≤ price N i := by
  unfold price edgeWeight
  split_ifs <;> decide

lemma price_le_load {J : Finset I} {N : I → Finset V} {v : V} {i : I}
    (hi : i ∈ J) (hv : v ∈ N i) : price N i ≤ load J N v :=
  single_le_sum (f := price N) (fun _ _ => Nat.zero_le _) (mem_incid.mpr ⟨hi, hv⟩)

private lemma count_of_load (Q : Finset V) (J : Finset I) (N : I → Finset V)
    (hsub : ∀ i ∈ J, N i ⊆ Q) (hthree : ∀ i ∈ J, (N i).card = 3)
    (hsmall : ∀ v ∈ Q, load J N v ≤ 3) : J.card ≤ Q.card := by
  have hp : ∀ v ∈ Q, (incid J N v).card ≤ 3 := by
    intro v hv
    have h : (incid J N v).card ≤ load J N v := by
      have he := sum_le_sum (s := incid J N v) (fun i _ => price_pos N i)
      rw [sum_const_nat (m := 1) (fun _ _ => rfl), mul_one] at he
      exact he
    exact h.trans (hsmall v hv)
  have hc := sum_le_sum hp
  rw [count Q J N hsub, sum_const_nat hthree, sum_const_nat (m := 3) (fun _ _ => rfl)] at hc
  omega

variable [DecidableEq I]

private lemma load_split (J : Finset I) (N : I → Finset V) (u : V) :
    (∑ i ∈ J \ incid J N u, price N i) + load J N u = ∑ i ∈ J, price N i :=
  sum_sdiff (filter_subset _ _)

/-- Removing row r, which costs two, leaves at most load(v) minus two
units on rows still containing v. -/
private lemma load_remainder {J : Finset I} {N : I → Finset V} {r : I} {u v : V}
    (hr : r ∈ J) (hsize : (N r).card = 2) (hu : u ∈ N r) (hv : v ∈ N r) :
    2 + load (J \ incid J N u) N v ≤ load J N v := by
  let K := J \ incid J N u
  have hnot : r ∉ incid K N v :=
    fun h => (mem_sdiff.mp (mem_incid.mp h).1).2 (mem_incid.mpr ⟨hr, hu⟩)
  have hs : insert r (incid K N v) ⊆ incid J N v :=
    insert_subset (mem_incid.mpr ⟨hr, hv⟩) (filter_subset_filter _ sdiff_subset)
  have h := sum_le_sum_of_subset (f := price N) hs
  rw [sum_insert hnot, show price N r = 2 by simp [price, edgeWeight, hsize]] at h
  exact h

private lemma shrink {J : Finset I} {N : I → Finset V} {r : I} {u v : V}
    (hr : r ∈ J) (hsize : (N r).card = 2) (hu : u ∈ N r) (hv : v ∈ N r)
    (hrank : ∀ i ∈ J, 1 ≤ (N i).card ∧ (N i).card ≤ 3)
    (hsmall : load J N v ≤ 3) :
    let K := J \ incid J N u
    let N' := fun i => (N i).erase v
    (∀ i ∈ K, 1 ≤ (N' i).card ∧ (N' i).card ≤ 3) ∧
    2 + ∑ i ∈ K, price N' i ≤ (∑ i ∈ K, price N i) + load J N v := by
  intro K N'
  have hrem : 2 + load K N v ≤ load J N v := load_remainder hr hsize hu hv
  have hthree (i : I) (hi : i ∈ K) (he : v ∈ N i) : (N i).card = 3 := by
    have hb := price_le_load hi he
    have hh := hrank i (mem_sdiff.mp hi).1
    unfold price edgeWeight at hb
    split_ifs at hb <;> omega
  constructor
  · intro i hi
    by_cases he : v ∈ N i
    · dsimp [N']
      rw [card_erase_of_mem he, hthree i hi he]
      decide
    · simpa only [N', erase_eq_of_notMem he] using hrank i (mem_sdiff.mp hi).1
  · have hp : ∀ i ∈ K, price N' i ≤ price N i + if v ∈ N i then price N i else 0 := by
      intro i hi
      by_cases he : v ∈ N i
      · simp only [N', price, card_erase_of_mem he, hthree i hi he, if_pos he]
        decide
      · simp [price, N', he]
    have hsum := sum_le_sum hp
    rw [sum_add_distrib, ← sum_filter] at hsum
    change (∑ i ∈ K, price N' i) ≤ (∑ i ∈ K, price N i) + load K N v at hsum
    omega

omit [DecidableEq I] in
/-- If a pair remains, choose the endpoint with the larger load. -/
private lemma orient (J : Finset I) (N : I → Finset V) {r : I} (h : (N r).card = 2) :
    ∃ u ∈ N r, ∃ v ∈ N r, u ≠ v ∧ load J N v ≤ load J N u := by
  obtain ⟨x, y, hxy, he⟩ := card_eq_two.mp h
  have hx : x ∈ N r := by simp [he]
  have hy : y ∈ N r := by simp [he]
  rcases le_total (load J N y) (load J N x) with hle | hle
  · exact ⟨x, hx, y, hy, hxy, hle⟩
  · exact ⟨y, hy, x, hx, hxy.symm, hle⟩

omit [DecidableEq I] in
/-- Mixed transversal bound, with multiplicities represented by indices. -/
theorem mixed_cover (Q : Finset V) (J : Finset I) (N : I → Finset V)
    (hsub : ∀ i ∈ J, N i ⊆ Q)
    (hrank : ∀ i ∈ J, 1 ≤ (N i).card ∧ (N i).card ≤ 3) :
    ∃ D : Finset V, D ⊆ Q ∧ Hits J N D ∧ 6 * D.card ≤ potential Q J N := by
  classical
  induction Q using Finset.strongInductionOn generalizing J N with
  | _ Q ih =>
    by_cases high : ∃ u ∈ Q, 4 ≤ load J N u
    · obtain ⟨u, hu, hload⟩ := high
      obtain ⟨D, hd, hhit, hcost⟩ := ih (Q.erase u) (erase_ssubset hu) (J \ incid J N u) N
        (residual hsub u) (fun _ hi => hrank _ (mem_sdiff.mp hi).1)
      refine ⟨insert u D, insert_subset hu (subset_trans hd (erase_subset _ _)),
        restore J N u hhit, ?_⟩
      have := load_split J N u
      have := card_erase_add_one hu
      have := card_insert_le u D
      unfold potential at hcost ⊢
      omega
    push Not at high
    have low : ∀ u ∈ Q, load J N u ≤ 3 := fun u hu => Nat.le_of_lt_succ (high u hu)
    by_cases pair : ∃ r ∈ J, (N r).card = 2
    · obtain ⟨r, hr, hsize⟩ := pair
      obtain ⟨u, hu, v, hv, hne, hle⟩ := orient J N hsize
      have huQ := hsub r hr hu
      have hvQ := hsub r hr hv
      let Q' := (Q.erase u).erase v
      let K := J \ incid J N u
      let N' := fun i => (N i).erase v
      have hQ : Q' ⊂ Q := Finset.ssubset_of_subset_of_ssubset (erase_subset _ _) (erase_ssubset huQ)
      have hsub' : ∀ i ∈ K, N' i ⊆ Q' := fun i hi =>
        erase_subset_erase v (residual hsub u i hi)
      obtain ⟨hrank', hprice⟩ := shrink hr hsize hu hv hrank (low v hvQ)
      obtain ⟨D, hd, hhit, hcost⟩ := ih Q' hQ K N' hsub' hrank'
      have hret : Hits K N D := by
        intro i hi
        obtain ⟨x, hx, he⟩ := hhit i hi
        exact ⟨x, hx, (mem_erase.mp he).2⟩
      refine ⟨insert u D, insert_subset huQ (subset_trans hd hQ.1), restore J N u hret, ?_⟩
      have hs : (∑ i ∈ K, price N i) + load J N u = ∑ i ∈ J, price N i :=
        load_split J N u
      have hq : Q'.card + 1 = (Q.erase u).card :=
        card_erase_add_one (mem_erase.mpr ⟨hne.symm, hvQ⟩)
      have := card_erase_add_one huQ
      have := card_insert_le u D
      change 2 + ∑ i ∈ K, price N' i ≤ (∑ i ∈ K, price N i) + load J N v at hprice
      unfold potential at hcost ⊢
      omega
    · have hthree : ∀ i ∈ J, (N i).card = 3 := by
        intro i hi
        have h2 : (N i).card ≠ 2 := fun e => pair ⟨i, hi, e⟩
        have h1 : (N i).card ≠ 1 := by
          intro hone
          obtain ⟨x, hx⟩ := card_pos.mp (show 0 < (N i).card from hrank i hi |>.1)
          have h := (price_le_load hi hx).trans (low x (hsub i hi hx))
          simp [price, edgeWeight, hone] at h
        have := hrank i hi
        omega
      obtain ⟨D, hd, hhit, hcost⟩ := triple_cover Q J N hsub hthree
      have := count_of_load Q J N hsub hthree low
      have hsum : (∑ i ∈ J, price N i) = J.card := by
        rw [sum_const_nat (m := 1) (fun i hi => by simp [price, edgeWeight, hthree i hi]), mul_one]
      refine ⟨D, hd, hhit, ?_⟩
      unfold potential
      omega

/-- Replace a large row by any actual three-element subset. -/
noncomputable def trimThree (A : Finset V) : Finset V :=
  if h : 3 ≤ A.card then (exists_subset_card_eq h).choose else A

omit [DecidableEq I] [DecidableEq V] in
lemma trimThree_subset (A : Finset V) : trimThree A ⊆ A := by
  unfold trimThree
  split_ifs with h
  · exact (exists_subset_card_eq h).choose_spec.1
  · exact subset_refl _

omit [DecidableEq I] [DecidableEq V] in
lemma trimThree_card (A : Finset V) : (trimThree A).card = min 3 A.card := by
  unfold trimThree
  split_ifs with h
  · exact (exists_subset_card_eq h).choose_spec.2.trans (min_eq_left h).symm
  · exact (min_eq_right (by omega)).symm

end Wow298.Rows
