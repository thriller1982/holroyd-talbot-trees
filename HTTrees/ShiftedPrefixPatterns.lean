module

public import HTTrees.IntervalFaces
public import Mathlib.Data.Finset.Card

@[expose] public section

namespace HTTrees

/-- The subfamily obtained by deleting the first q positions. -/
def shiftedTail (P : Finset (Finset ℕ)) (q : ℕ) : Finset (Finset ℕ) :=
  P.filter (fun T => Disjoint T (Finset.range q))

def shiftedRank (P : Finset (Finset ℕ)) (k : ℕ) : Finset (Finset ℕ) :=
  P.filter (fun A => A.card = k)

def shiftedPattern (P : Finset (Finset ℕ)) (q k : ℕ) (S : Finset ℕ) : Finset (Finset ℕ) :=
  (shiftedRank P k).filter (fun A => A ∩ Finset.range q = S)

theorem tail_face_add_prefix {P : Finset (Finset ℕ)} {m q : ℕ}
    (hdown : DownwardFaces P) (hshift : ShiftedFaces P) (hext : FacesExtendTo P m)
    {T S : Finset ℕ} (hT : T ∈ P) (htail : Disjoint T (Finset.range q))
    (hcard : q+T.card ≤ m) (hS : S ⊆ Finset.range q) : T ∪ S ∈ P := by
  apply marker_all_subsets hdown hshift (m:=q+T.card) (k:=q)
    (fun s hs hh => hext s hs (hh.trans_le hcard)) hT rfl htail hS

theorem shiftedPattern_as_image {P : Finset (Finset ℕ)} {m q k : ℕ}
    (hdown : DownwardFaces P) (hshift : ShiftedFaces P) (hext : FacesExtendTo P m)
    {S : Finset ℕ} (hS : S ⊆ Finset.range q) (hk : S.card ≤ k)
    (hm : q+(k-S.card) ≤ m) :
    shiftedPattern P q k S = (shiftedRank (shiftedTail P q) (k-S.card)).image (fun T => T ∪ S) := by
  classical
  ext A
  simp only [shiftedPattern,shiftedRank,shiftedTail,Finset.mem_filter,Finset.mem_image]
  constructor
  · rintro ⟨⟨hA,hAc⟩,hpre⟩
    let T := A \ Finset.range q
    have htail : Disjoint T (Finset.range q) := Finset.disjoint_sdiff.symm
    have ht : T ∪ S = A := by
      rw [← hpre]
      exact Finset.sdiff_union_inter A (Finset.range q)
    have hTc : T.card = k-S.card := by
      have hh := Finset.card_sdiff_add_card_inter (s:=A) (t:=Finset.range q)
      rw [hpre,hAc] at hh
      change T.card+S.card=k at hh
      omega
    exact ⟨T,⟨⟨hdown A hA Finset.sdiff_subset,htail⟩,hTc⟩,ht⟩
  · rintro ⟨T,⟨⟨hT,htail⟩,hTc⟩,rfl⟩
    refine ⟨⟨tail_face_add_prefix hdown hshift hext hT htail (by rwa [hTc]) hS,?_⟩,?_⟩
    · rw [Finset.card_union_of_disjoint (htail.mono_right hS),hTc]
      omega
    · rw [Finset.union_inter_distrib_right,Finset.disjoint_iff_inter_eq_empty.mp htail,
        Finset.inter_eq_left.mpr hS,Finset.empty_union]

/-- Every specified prefix pattern has exactly as many realizations
as the remaining rank in the tail. -/
theorem shiftedPattern_card {P : Finset (Finset ℕ)} {m q k : ℕ}
    (hdown : DownwardFaces P) (hshift : ShiftedFaces P) (hext : FacesExtendTo P m)
    {S : Finset ℕ} (hS : S ⊆ Finset.range q) (hk : S.card ≤ k)
    (hm : q+(k-S.card) ≤ m) :
    (shiftedPattern P q k S).card = (shiftedRank (shiftedTail P q) (k-S.card)).card := by
  classical
  rw [shiftedPattern_as_image hdown hshift hext hS hk hm]
  apply Finset.card_image_of_injOn
  intro T hT U hU h
  have H (A : Finset ℕ) (hA : A ∈ shiftedRank (shiftedTail P q) (k-S.card)) :
      (A ∪ S) \ Finset.range q = A := by
    have hAd : Disjoint A (Finset.range q) := (Finset.mem_filter.mp (Finset.mem_filter.mp hA).1).2
    rw [Finset.union_sdiff_distrib,Finset.sdiff_eq_self_of_disjoint hAd,
      Finset.sdiff_eq_empty_iff_subset.mpr hS,Finset.union_empty]
  exact (H T hT).symm.trans ((congrArg (fun A : Finset ℕ => A \ Finset.range q) h).trans (H U hU))

/-- The binary split of a tail layer: its part using the next position
is in bijection with the one-smaller layer after deleting that position. -/
theorem shiftedTail_rank_succ_step {P : Finset (Finset ℕ)} {m q k : ℕ}
    (hdown : DownwardFaces P) (hshift : ShiftedFaces P) (hext : FacesExtendTo P m)
    (hm : (q+1)+k ≤ m) :
    (shiftedRank (shiftedTail P q) (k+1)).card =
      (shiftedRank (shiftedTail P (q+1)) (k+1)).card +
      (shiftedRank (shiftedTail P (q+1)) k).card := by
  classical
  let R := shiftedRank (shiftedTail P q) (k+1)
  have noQ : R.filter (fun A => q ∉ A) = shiftedRank (shiftedTail P (q+1)) (k+1) := by
    ext A
    simp only [R,shiftedRank,shiftedTail,Finset.mem_filter,Finset.range_add_one,
      Finset.disjoint_insert_right]
    tauto
  have yesQ : R.filter (fun A => q ∈ A) =
      (shiftedRank (shiftedTail P (q+1)) k).image (insert q) := by
    ext A
    simp only [R,shiftedRank,shiftedTail,Finset.mem_filter,Finset.mem_image]
    constructor
    · rintro ⟨⟨⟨hA,hAd⟩,hAc⟩,hq⟩
      have he := Finset.erase_subset q A
      refine ⟨A.erase q,⟨⟨hdown A hA he,?_⟩,?_⟩,Finset.insert_erase hq⟩
      · rw [Finset.range_add_one,Finset.disjoint_insert_right]
        exact ⟨Finset.notMem_erase _ _,hAd.mono_left he⟩
      · rw [Finset.card_erase_of_mem hq,hAc,Nat.add_sub_cancel]
    · rintro ⟨T,⟨⟨hT,hTd⟩,hTc⟩,rfl⟩
      have hq : q ∉ T := fun h => Finset.disjoint_left.mp hTd h (by simp)
      have hAdd := tail_face_add_prefix hdown hshift hext hT hTd (by rwa [hTc])
        (S:={q}) (by simp)
      have hAdd' : insert q T ∈ P := by simpa [Finset.union_comm] using hAdd
      refine ⟨⟨⟨hAdd',?_⟩,by rw [Finset.card_insert_of_notMem hq,hTc]⟩,
        Finset.mem_insert_self _ _⟩
      rw [Finset.disjoint_insert_left]
      exact ⟨by simp,hTd.mono_right (Finset.range_subset_range.mpr (by omega))⟩
  have hinj : Set.InjOn (insert q) (shiftedRank (shiftedTail P (q+1)) k : Set (Finset ℕ)) := by
    intro A hA B hB H
    have no_mem (T : Finset ℕ) (hT : T ∈ shiftedRank (shiftedTail P (q+1)) k) : q ∉ T :=
      fun h => Finset.disjoint_left.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hT).1).2 h (by simp)
    simpa only [Finset.erase_insert (no_mem A hA),Finset.erase_insert (no_mem B hB)] using
      congrArg (fun S : Finset ℕ => S.erase q) H
  have H := Finset.card_filter_add_card_filter_not (s:=R) (fun A => q ∈ A)
  rw [noQ,yesQ,Finset.card_image_of_injOn hinj,add_comm] at H
  exact H.symm

#print axioms shiftedPattern_card
#print axioms shiftedTail_rank_succ_step

end HTTrees
