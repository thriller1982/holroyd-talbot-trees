module

public import HTTrees.ShiftedHeadDeletion
public import HTTrees.GenericGradedCrossCuts
public import HTTrees.ExteriorPivotLink

@[expose] public section

namespace HTTrees

def headLink (P : Finset (Finset ℕ)) : Finset (Finset ℕ) :=
  (P.filter (0∈·)).image (fun A=>headDrop (A.erase 0))

theorem mem_headLink {P : Finset (Finset ℕ)} {A : Finset ℕ} :
    A∈headLink P ↔ insert 0 (headLift A)∈P := by
  rw [headLink,Finset.mem_image]
  constructor
  · rintro ⟨S,hS,rfl⟩
    rw [headLift_drop (Finset.notMem_erase _ _),Finset.insert_erase (Finset.mem_filter.mp hS).2]
    exact (Finset.mem_filter.mp hS).1
  · intro h
    exact ⟨insert 0 (headLift A),Finset.mem_filter.mpr ⟨h,Finset.mem_insert_self _ _⟩,by
      rw [Finset.erase_insert (zero_notMem_headLift A),headDrop_lift]⟩

theorem headLink_card (P : Finset (Finset ℕ)) :
    (headLink P).card=(P.filter (0∈·)).card := by
  rw [headLink,Finset.card_image_of_injOn]
  intro A hA B hB E
  have E' := congrArg (fun S=>insert 0 (headLift S)) E
  change insert 0 (headLift (headDrop (A.erase 0)))=insert 0 (headLift (headDrop (B.erase 0))) at E'
  rwa [headLift_drop (Finset.notMem_erase _ _),headLift_drop (Finset.notMem_erase _ _),
    Finset.insert_erase (Finset.mem_filter.mp hA).2,Finset.insert_erase (Finset.mem_filter.mp hB).2] at E'

theorem headDeletion_headLink_count (P : Finset (Finset ℕ)) :
    (headDeletion P).card+(headLink P).card=P.card := by
  have e : (headDeletion P).card=(P.filter (0∉·)).card := by
    rw [headDeletion,Finset.card_image_of_injOn]
    · congr 1
      ext A
      rw [Finset.mem_filter]; exact mem_shiftedTail_one
    · intro A hA B hB E
      rw [← headLift_drop (mem_shiftedTail_one.mp hA).2,← headLift_drop (mem_shiftedTail_one.mp hB).2,E]
  rw [e,headLink_card,Nat.add_comm,Finset.card_filter_add_card_filter_not]

theorem headLink_shifted {P : Finset (Finset ℕ)} (hP : ShiftedFaces P) :
    ShiftedFaces (headLink P) := by
  intro S hS x y hxy hy hx
  have H := hP _ (mem_headLink.mp hS) (show x+1<y+1 by omega)
    (Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨y,hy,rfl⟩) : y+1∈insert 0 (headLift S))
    (show x+1∉insert 0 (headLift S) from fun z => by
      rcases Finset.mem_insert.mp z with H | H
      · omega
      · obtain ⟨i,hi,he⟩ := Finset.mem_map.mp H
        change i+1=x+1 at he
        exact hx (Nat.succ.inj he ▸ hi))
  apply mem_headLink.mpr
  rw [headLift,Finset.map_insert,Finset.map_erase]
  rw [Finset.erase_insert_of_ne (by omega : 0≠y+1),Finset.insert_comm (x+1) 0] at H
  exact H

theorem headLift_inter (A B : Finset ℕ) : headLift (A∩B)=headLift A∩headLift B := by
  unfold headLift
  exact Finset.map_inter A B

theorem headDelete_link_cross {P Q : Finset (Finset ℕ)}
    (hPQ : ∀ A∈P, ∀ B∈Q, ¬Disjoint A B) :
    ∀ A∈headDeletion P, ∀ B∈headLink Q, ¬Disjoint A B := by
  intro A hA B hB hd
  apply hPQ _ (mem_headDeletion.mp hA) _ (mem_headLink.mp hB)
  apply Finset.disjoint_left.mpr
  intro x hx hy
  rcases Finset.mem_insert.mp hy with rfl | hy
  · exact zero_notMem_headLift A hx
  · have H : x∈headLift (A∩B) := headLift_inter A B ▸ Finset.mem_inter.mpr ⟨hx,hy⟩
    rw [Finset.disjoint_iff_inter_eq_empty.mp hd,headLift,Finset.map_empty] at H
    exact (Finset.notMem_empty x) H

/-- If two common shifted families cross-intersect, deleting the first
point from both forces two-fold intersection. -/
theorem headDelete_two_cross {P Q : Finset (Finset ℕ)} (hQ : ShiftedFaces Q)
    (hPQ : ∀ A∈P, ∀ B∈Q, ¬Disjoint A B) :
    ∀ A∈headDeletion P, ∀ B∈headDeletion Q, 2 ≤ (A∩B).card := by
  intro A hA B hB
  have hAP := mem_headDeletion.mp hA
  have hBQ := mem_headDeletion.mp hB
  have ht := hPQ _ hAP _ hBQ
  have D : ((headLift A)∩(headLift B)).card=(A∩B).card := by
    rw [←headLift_inter,headLift,Finset.card_map]
  by_contra! h
  have h' : ((headLift A)∩(headLift B)).card=1 := by
    have H := Finset.card_pos.mpr (Finset.not_disjoint_iff_nonempty_inter.mp ht)
    omega
  obtain ⟨x,xe⟩ := Finset.card_eq_one.mp h'
  have X := Finset.mem_inter.mp (show x∈headLift A∩headLift B by simp [xe])
  have xp : 0<x := by by_contra! h; exact zero_notMem_headLift A ((Nat.eq_zero_of_le_zero h) ▸ X.1)
  have shifted := hQ _ hBQ xp X.2 (zero_notMem_headLift B)
  apply hPQ _ hAP _ shifted
  apply Finset.disjoint_left.mpr
  intro y hyA hyB
  rcases Finset.mem_insert.mp hyB with rfl|hyB
  · exact zero_notMem_headLift A hyA
  · obtain ⟨hne,hy⟩ := Finset.mem_erase.mp hyB
    have H := Finset.mem_inter.mpr ⟨hyA,hy⟩
    rw [xe,Finset.mem_singleton] at H
    exact hne H

#print axioms headDelete_two_cross
end HTTrees
