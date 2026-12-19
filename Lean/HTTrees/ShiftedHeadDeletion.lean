module

public import HTTrees.ShiftedTailNormalized

@[expose] public section

namespace HTTrees

open PowerSeries ForestAnalytic
open scoped PowerSeries

def headLift (S : Finset ℕ) : Finset ℕ :=
  S.map ⟨fun x => x+1,fun _ _ h => Nat.succ.inj h⟩

def headDrop (S : Finset ℕ) : Finset ℕ := S.image (fun x => x-1)

def headDeletion (P : Finset (Finset ℕ)) : Finset (Finset ℕ) :=
  (shiftedTail P 1).image headDrop

@[simp] theorem headDrop_lift (S : Finset ℕ) : headDrop (headLift S)=S := by
  ext x
  simp only [headDrop,headLift,Finset.mem_image,Finset.mem_map]
  constructor
  · rintro ⟨_,⟨j,hj,rfl⟩,rfl⟩
    simpa
  · intro hx
    exact ⟨x+1,⟨x,hx,rfl⟩,by simp⟩

theorem headLift_drop {S : Finset ℕ} (h : 0∉S) : headLift (headDrop S)=S := by
  ext x
  simp only [headDrop,headLift,Finset.mem_image,Finset.mem_map]
  constructor
  · rintro ⟨_,⟨j,hj,rfl⟩,rfl⟩
    have H : 0<j := by by_contra! h'; exact h ((Nat.eq_zero_of_le_zero h') ▸ hj)
    change j-1+1∈S
    simpa [Nat.sub_add_cancel H] using hj
  · intro hx
    have H : 0<x := by by_contra! h'; exact h ((Nat.eq_zero_of_le_zero h') ▸ hx)
    exact ⟨x-1,⟨x,hx,rfl⟩,Nat.sub_add_cancel H⟩

theorem zero_notMem_headLift (S : Finset ℕ) : 0∉headLift S := by
  intro h
  obtain ⟨i,hi,he⟩ := Finset.mem_map.mp h
  change i+1=0 at he
  omega

theorem mem_shiftedTail_one {P : Finset (Finset ℕ)} {A : Finset ℕ} :
    A∈shiftedTail P 1 ↔ A∈P ∧ 0∉A := by simp [shiftedTail,Finset.range_one]

theorem mem_headDeletion {P : Finset (Finset ℕ)} {A : Finset ℕ} :
    A∈headDeletion P ↔ headLift A∈P := by
  rw [headDeletion,Finset.mem_image]
  constructor
  · rintro ⟨S,hS,rfl⟩
    obtain ⟨hSP,hS0⟩ := mem_shiftedTail_one.mp hS
    rwa [headLift_drop hS0]
  · intro h
    exact ⟨headLift A,mem_shiftedTail_one.mpr ⟨h,zero_notMem_headLift _⟩,headDrop_lift _⟩

theorem headDeletion_downward {P : Finset (Finset ℕ)} (hd : DownwardFaces P) :
    DownwardFaces (headDeletion P) := by
  intro S hS T hTS
  exact mem_headDeletion.mpr (hd _ (mem_headDeletion.mp hS) (Finset.map_subset_map.mpr hTS))

theorem headDeletion_shifted {P : Finset (Finset ℕ)} (hs : ShiftedFaces P) :
    ShiftedFaces (headDeletion P) := by
  intro S hS x y hxy hy hx
  have H := hs _ (mem_headDeletion.mp hS) (show x+1<y+1 by omega)
    (Finset.mem_map.mpr ⟨y,hy,rfl⟩ : y+1∈headLift S)
    (show x+1∉headLift S from fun H => by
      obtain ⟨i,hi,he⟩ := Finset.mem_map.mp H
      change i+1=x+1 at he
      exact hx (Nat.succ.inj he ▸ hi))
  apply mem_headDeletion.mpr
  rw [headLift,Finset.map_insert,Finset.map_erase]
  exact H

theorem headDeletion_extends {P : Finset (Finset ℕ)} {m : ℕ}
    (hd : DownwardFaces P) (hs : ShiftedFaces P) (he : FacesExtendTo P m) :
    FacesExtendTo (headDeletion P) (m-1) := by
  intro S hS hSc
  have hL := mem_headDeletion.mp hS
  have hc : (headLift S).card=S.card := Finset.card_map _
  have h0 := zero_notMem_headLift S
  have hLS : insert 0 (headLift S)∈P := by
    have H := tail_face_add_prefix hd hs he hL (q:=1) (by simpa [Finset.range_one] using h0)
      (by rw [hc]; omega) (by simp : ({0} : Finset ℕ)⊆Finset.range 1)
    simpa [Finset.union_singleton] using H
  obtain ⟨z,hz,hzP⟩ := he _ hLS (by rw [Finset.card_insert_of_notMem h0,hc]; omega)
  have hz0 : 0<z := by by_contra! h; exact hz ((Nat.eq_zero_of_le_zero h) ▸ Finset.mem_insert_self _ _)
  have hzL : z∉headLift S := fun h => hz (Finset.mem_insert_of_mem h)
  refine ⟨z-1,?_,mem_headDeletion.mpr ?_⟩
  · intro h
    exact hzL (Finset.mem_map.mpr ⟨z-1,h,Nat.sub_add_cancel hz0⟩)
  · have H := hd _ hzP (show insert z (headLift S)⊆insert z (insert 0 (headLift S)) from
      Finset.insert_subset_insert z (Finset.subset_insert _ _))
    rw [headLift,Finset.map_insert]
    change insert (z-1+1) (headLift S) ∈ P
    rwa [Nat.sub_add_cancel hz0]

theorem shiftedNormalized_headDeletion (P : Finset (Finset ℕ)) (m : ℕ) :
    shiftedNormalized (headDeletion P) m = shiftedNormalized (shiftedTail P 1) m := by
  rw [headDeletion,shiftedNormalized,shiftedNormalized,Finset.sum_image]
  · congr 1
    apply Finset.sum_congr rfl
    intro S hS
    have HH := congrArg Finset.card (headLift_drop (mem_shiftedTail_one.mp hS).2)
    simp only [headLift,Finset.card_map] at HH
    rw [HH]
  · intro A hA B hB h
    rw [← headLift_drop (mem_shiftedTail_one.mp hA).2,← headLift_drop (mem_shiftedTail_one.mp hB).2,h]

theorem headDeletion_normalized_coeff {P : Finset (Finset ℕ)} {m k : ℕ}
    (hd : DownwardFaces P) (hs : ShiftedFaces P) (he : FacesExtendTo P m) (hk : k+1≤m) :
    coeff k (shiftedNormalized (headDeletion P) (m-1))=coeff k (shiftedNormalized P m) := by
  rw [shiftedNormalized_headDeletion]
  exact shiftedNormalized_tail_coeff hd hs he (by omega)

#print axioms headDeletion_normalized_coeff

end HTTrees
