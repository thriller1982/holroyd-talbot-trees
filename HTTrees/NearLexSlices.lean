module

public import HTTrees.CrossPrefix
public import HTTrees.ShiftedTerminalWeights
public import HTTrees.PivotalTrace

@[expose] public section

namespace HTTrees

private theorem prefixCount_block_tail {S : Finset ℕ} {m i e : ℕ}
    (hS : S ⊆ Finset.range (m-i)) (he : m-i≤e) :
    prefixCount (S∪highBlock m i) e=S.card+(min m e-(m-i)) := by
  let R := Finset.range (m-i)
  have hc : S∩Finset.range e = S :=
    Finset.inter_eq_left.mpr (hS.trans (Finset.range_subset_range.mpr he))
  have ht : highBlock m i∩Finset.range e = Finset.range (min m e)\R := by
    ext x
    simp only [highBlock,R,Finset.mem_inter,Finset.mem_sdiff,Finset.mem_range,Nat.lt_min]
    tauto
  have hd : Disjoint S (Finset.range (min m e)\R) :=
    Finset.disjoint_left.mpr (fun x hx hy => (Finset.mem_sdiff.mp hy).2 (hS hx))
  unfold prefixCount
  rw [Finset.union_inter_distrib_right,hc,ht,Finset.card_union_of_disjoint hd,
    Finset.card_sdiff_of_subset (Finset.range_subset_range.mpr (by omega)),
    Finset.card_range,Finset.card_range]

private theorem prefixCount_block_head {S : Finset ℕ} {m i e : ℕ} (he : e≤m-i) :
    prefixCount (S∪highBlock m i) e=prefixCount S e := by
  unfold prefixCount
  have h : highBlock m i∩Finset.range e = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨hl,hr⟩ := Finset.mem_inter.mp hx
    exact (Finset.mem_sdiff.mp hl).2 (Finset.range_subset_range.mpr he hr)
  rw [Finset.union_inter_distrib_right,h,Finset.union_empty]

/-- Strip both prescribed terminal intervals from a pair of shifted
cross-intersecting families in complementary ranks. Their lower
sections remain cross-intersecting even when their lengths differ. -/
theorem nearLex_slices_cross {P Q : Finset (Finset ℕ)} (hs : ShiftedFaces Q)
    (hCross : ∀ A∈P,∀ B∈Q,1≤(A∩B).card)
    {k b i j : ℕ} (hi : i≤k) (hj : j≤b)
    {S T : Finset ℕ}
    (hS : S⊆Finset.range (k+b-i-1)) (hT : T⊆Finset.range (k+b-j-1))
    (hSc : S.card=k-i) (hTc : T.card=b-j)
    (hSp : S∪highBlock (k+b) i∈P) (hTq : T∪highBlock (k+b) j∈Q) :
    1≤(S∩T).card := by
  obtain ⟨e,he⟩ := cross_prefix_witness hs 1 hCross hSp hTq
  have hC (A : Finset ℕ) {u : ℕ} (hA : A.card=u) :
      prefixCount A e≤u := (Finset.card_le_card Finset.inter_subset_left).trans_eq hA
  have hD (A : Finset ℕ) {u : ℕ} (hA : A.card=u) :
      prefixCount A e≤u := hC A hA
  have hAcard {p q l : ℕ} (h : l≤p) {A : Finset ℕ}
      (hR : A⊆Finset.range (p+q-l)) (hA : A.card=p-l) : (A∪highBlock (p+q) l).card=p := by
    have H : Disjoint A (highBlock (p+q) l) := Finset.disjoint_left.mpr
      (fun x hx hy => (Finset.mem_sdiff.mp hy).2 (hR hx))
    rw [Finset.card_union_of_disjoint H,hA,highBlock,
      Finset.card_sdiff_of_subset (Finset.range_subset_range.mpr (Nat.sub_le ..)),
      Finset.card_range,Finset.card_range]
    omega
  have hcS := hAcard (q:=b) hi (hS.trans (Finset.range_subset_range.mpr (Nat.sub_le ..))) hSc
  have hTR : T⊆Finset.range (b+k-j) := by
    rw [Nat.add_comm b k]
    exact hT.trans (Finset.range_subset_range.mpr (Nat.sub_le ..))
  have hcT := hAcard (q:=k) hj hTR hTc
  rw [Nat.add_comm b k] at hcT
  have heS : e≤k+b-i := by
    by_contra! h
    rw [prefixCount_block_tail (hS.trans (Finset.range_subset_range.mpr (Nat.sub_le ..))) h.le,hSc] at he
    have HB := hC _ hcT
    have Hmin := min_le_right (k+b) e
    omega
  have heT : e≤k+b-j := by
    by_contra! h
    rw [prefixCount_block_tail (hT.trans (Finset.range_subset_range.mpr (Nat.sub_le ..))) h.le,hTc] at he
    have HA := hD _ hcS
    have Hmin := min_le_right (k+b) e
    omega
  rw [prefixCount_block_head heS,prefixCount_block_head heT] at he
  have HI := prefixCount_pair_bound S T e
  omega

#print axioms nearLex_slices_cross

end HTTrees
