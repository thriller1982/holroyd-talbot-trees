module

public import HTTrees.OrdinaryShift

@[expose] public section

namespace HTTrees

def UpwardIn (R : Finset ℕ) (P : Finset (Finset ℕ)) : Prop :=
  ∀ A∈P, ∀ B : Finset ℕ, A⊆B → B⊆R → B∈P

theorem ordinaryShift_upwardIn {R : Finset ℕ} {P : Finset (Finset ℕ)} {x y : ℕ}
    (hxy : x≠y) (hxR : x∈R) (hyR : y∈R) (hP : UpwardIn R P) :
    UpwardIn R (ordinaryShift x y P) := by
  intro A hA B hAB hBR
  by_cases ha : A∈P
  · have hb := hP A ha B hAB hBR
    have HshiftA : moveLeft x y A∈P := by
      rcases mem_ordinaryShift.mp hA with ⟨_,H⟩ | ⟨H,_⟩
      · exact H
      · exact False.elim (H ha)
    apply mem_ordinaryShift.mpr
    refine Or.inl ⟨hb,?_⟩
    rw [moveLeft_eq]
    split
    · rename_i h
      obtain ⟨hy,hx⟩ := h
      have hbox : insert x (B.erase y) ⊆ R :=
        Finset.insert_subset_iff.mpr ⟨hxR,(Finset.erase_subset _ _).trans hBR⟩
      by_cases hyA : y∈A
      · rw [moveLeft_eq,ite_eq_left ⟨hyA,fun h => hx (hAB h)⟩] at HshiftA
        exact hP _ HshiftA _ (Finset.insert_subset_insert x (Finset.erase_subset_erase _ hAB)) hbox
      · exact hP _ ha _ (fun z hz => Finset.mem_insert_of_mem
          (Finset.mem_erase.mpr ⟨fun e => hyA (e ▸ hz),hAB hz⟩)) hbox
    · exact hb
  · obtain ⟨C,hC,hyC,hxC,rfl⟩ := ordinaryShift_new_source hA ha
    have hxB : x∈B := hAB (Finset.mem_insert_self _ _)
    by_cases hB : B∈P
    · exact mem_ordinaryShift.mpr (Or.inl ⟨hB,by rw [moveLeft_eq,ite_eq_right (by simp [hxB])]; exact hB⟩)
    · apply mem_ordinaryShift.mpr
      refine Or.inr ⟨hB,insert y (B.erase x), ?_, ?_⟩
      · apply hP C hC
        · intro z hz
          by_cases hzy : z=y
          · exact Finset.mem_insert.mpr (Or.inl hzy)
          · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr
              ⟨fun e => hxC (e ▸ hz),hAB (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hzy,hz⟩))⟩)
        · exact Finset.insert_subset_iff.mpr ⟨hyR,(Finset.erase_subset _ _).trans hBR⟩
      · have hyB : y∉B := by
          intro h
          apply hB (hP C hC B ?_ hBR)
          intro z hz
          by_cases hzy : z=y
          · exact hzy ▸ h
          · exact hAB (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hzy,hz⟩))
        rw [moveLeft_eq,ite_eq_left ⟨Finset.mem_insert_self _ _,by simp [hxy]⟩,
          Finset.erase_insert (by simp [hyB]),Finset.insert_erase hxB]

def rankLayer (P : Finset (Finset ℕ)) (k : ℕ) : Finset (Finset ℕ) :=
  P.filter (fun A => A.card=k)

theorem ordinaryShift_rankLayer (x y : ℕ) (P : Finset (Finset ℕ)) (k : ℕ) :
    rankLayer (ordinaryShift x y P) k = ordinaryShift x y (rankLayer P k) := by
  ext A
  simp only [rankLayer,Finset.mem_filter,mem_ordinaryShift,card_moveLeft]
  constructor
  · rintro ⟨H,hk⟩
    rcases H with ⟨ha,hb⟩ | ⟨ha,B,hB,hEq⟩
    · exact Or.inl ⟨⟨ha,hk⟩,hb,hk⟩
    · have hBk : B.card=k := by rw [← card_moveLeft x y B,hEq,hk]
      exact Or.inr ⟨fun h => ha h.1,B,⟨hB,hBk⟩,hEq⟩
  · rintro (⟨⟨ha,hk⟩,hb,_⟩ | ⟨ha,B,⟨hB,hk⟩,hEq⟩)
    · exact ⟨Or.inl ⟨ha,hb⟩,hk⟩
    · have hAk : A.card=k := by rw [← hEq,card_moveLeft,hk]
      exact ⟨Or.inr ⟨fun h => ha ⟨h,hAk⟩,B,hB,hEq⟩,hAk⟩

theorem ordinaryShift_rankLayer_card (x y : ℕ) (P : Finset (Finset ℕ)) (k : ℕ) :
    (rankLayer (ordinaryShift x y P) k).card = (rankLayer P k).card := by
  rw [ordinaryShift_rankLayer,card_ordinaryShift]

#print axioms ordinaryShift_upwardIn
#print axioms ordinaryShift_rankLayer_card

end HTTrees
