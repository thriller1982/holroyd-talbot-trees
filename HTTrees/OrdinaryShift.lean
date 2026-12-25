module

public import HTTrees.IntervalFaces
public import Mathlib.Combinatorics.SetFamily.Compression.UV

@[expose] public section

namespace HTTrees

open scoped FinsetFamily

def moveLeft (x y : ℕ) (A : Finset ℕ) : Finset ℕ :=
  UV.compress ({x} : Finset ℕ) {y} A

def ordinaryShift (x y : ℕ) (P : Finset (Finset ℕ)) : Finset (Finset ℕ) :=
  UV.compression ({x} : Finset ℕ) {y} P

theorem moveLeft_eq (x y : ℕ) (A : Finset ℕ) :
    moveLeft x y A = if y ∈ A ∧ x ∉ A then insert x (A.erase y) else A := by
  simp only [moveLeft,UV.compress,Finset.disjoint_singleton_left,
    Finset.singleton_subset_iff]
  by_cases h : y∈A ∧ x∉A
  · have hxy : x ≠ y := fun e => h.2 (e ▸ h.1)
    rw [ite_eq_left h,ite_eq_left ⟨h.2,h.1⟩]
    ext z
    simp only [Finset.mem_sdiff,Finset.mem_union,Finset.mem_singleton,
      Finset.mem_insert,Finset.mem_erase]
    constructor
    · rintro ⟨hz | rfl,hne⟩
      · exact Or.inr ⟨hne,hz⟩
      · exact Or.inl rfl
    · rintro (rfl | ⟨hne,hz⟩)
      · exact ⟨Or.inr rfl,hxy⟩
      · exact ⟨Or.inl hz,hne⟩
  · rw [ite_eq_right h,ite_eq_right (fun hh => h ⟨hh.2,hh.1⟩)]

theorem mem_ordinaryShift {x y : ℕ} {P : Finset (Finset ℕ)} {A : Finset ℕ} :
    A∈ordinaryShift x y P ↔ A∈P ∧ moveLeft x y A∈P ∨ A∉P ∧ ∃ B∈P,moveLeft x y B=A :=
  UV.mem_compression

theorem card_ordinaryShift (x y : ℕ) (P : Finset (Finset ℕ)) :
    (ordinaryShift x y P).card=P.card := UV.card_compression _ _ _

theorem card_moveLeft (x y : ℕ) (A : Finset ℕ) :
    (moveLeft x y A).card=A.card := UV.card_compress (by simp) _

/-- Each new set occupies the left position and vacates the right one. -/
theorem ordinaryShift_new_source {x y : ℕ} {P : Finset (Finset ℕ)} {A : Finset ℕ}
    (hA : A ∈ ordinaryShift x y P) (hnew : A∉P) :
    ∃ B∈P,y∈B ∧ x∉B ∧ A=insert x (B.erase y) := by
  rcases mem_ordinaryShift.mp hA with ⟨H,_⟩ | ⟨_,B,hB,H⟩
  · exact False.elim (hnew H)
  rw [moveLeft_eq] at H
  split at H
  · rename_i h
    exact ⟨B,hB,h.1,h.2,H.symm⟩
  · exact False.elim (hnew (H ▸ hB))

theorem ordinaryShift_subfamily {x y : ℕ} {P Q : Finset (Finset ℕ)} (hxy : x<y)
    (hQ : ShiftedFaces Q) (hPQ : P⊆Q) : ordinaryShift x y P ⊆ Q := by
  intro A hA
  by_cases h : A∈P
  · exact hPQ h
  · obtain ⟨B,hB,hy,hx,rfl⟩ := ordinaryShift_new_source hA h
    exact hQ B (hPQ hB) hxy hy hx

theorem ordinaryShift_rank_eq {x y : ℕ} {P : Finset (Finset ℕ)} {r : ℕ}
    (hP : ∀ A∈P,A.card=r) {B : Finset ℕ} (hB : B∈ordinaryShift x y P) :
    B.card=r := by
  by_cases h : B∈P
  · exact hP B h
  · obtain ⟨A,hA,hy,hx,rfl⟩ := ordinaryShift_new_source hB h
    have H := card_moveLeft x y A
    rw [moveLeft_eq,ite_eq_left ⟨hy,hx⟩] at H
    exact H.trans (hP A hA)

theorem ordinaryShift_eq_of_closed {x y : ℕ} {P : Finset (Finset ℕ)}
    (h : ∀ A∈P,y∈A → x∉A → insert x (A.erase y)∈P) :
    ordinaryShift x y P = P := by
  apply Finset.eq_of_subset_of_card_le _ (by rw [card_ordinaryShift])
  intro A hA
  by_contra hn
  obtain ⟨B,hB,hy,hx,rfl⟩ := ordinaryShift_new_source hA hn
  exact hn (h B hB hy hx)

/-- Replacement of y by x preserves intersections with a fixed set
unless that fixed set itself can make the same replacement. -/
theorem inter_card_le_replacement {A B : Finset ℕ} {x y : ℕ}
    (hy : y∈A) (hx : x∉A) (hB : y∈B → x∈B) :
    (A∩B).card ≤ (insert x (A.erase y)∩B).card := by
  by_cases h : y∈B
  · have hxB := hB h
    have HA : insert x (A.erase y)∩B = insert x ((A∩B).erase y) := by
      ext z
      simp only [Finset.mem_insert,Finset.mem_inter,Finset.mem_erase]
      constructor
      · rintro ⟨rfl | ⟨hn,ha⟩,hb⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hn,ha,hb⟩
      · rintro (rfl | ⟨hn,ha,hb⟩)
        · exact ⟨Or.inl rfl,hxB⟩
        · exact ⟨Or.inr ⟨hn,ha⟩,hb⟩
    rw [HA,Finset.card_insert_of_notMem (by simp [hx]),Finset.card_erase_add_one
      (Finset.mem_inter.mpr ⟨hy,h⟩)]
  · apply Finset.card_le_card
    intro z hz
    obtain ⟨ha,hb⟩ := Finset.mem_inter.mp hz
    exact Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem
      (Finset.mem_erase.mpr ⟨fun el => h (el ▸ hb),ha⟩),hb⟩

theorem inter_card_replacement_both {A B : Finset ℕ} {x y : ℕ}
    (hyA : y∈A) (hxA : x∉A) (hyB : y∈B) (hxB : x∉B) :
    (insert x (A.erase y)∩insert x (B.erase y)).card = (A∩B).card := by
  have H : insert x (A.erase y)∩insert x (B.erase y) = insert x ((A∩B).erase y) := by
    ext z
    by_cases h : z=x <;> simp [h,and_assoc,and_left_comm]
  rw [H,Finset.card_insert_of_notMem (by simp [hxA]),Finset.card_erase_add_one
    (Finset.mem_inter.mpr ⟨hyA,hyB⟩)]

private theorem inter_replacement_mixed {A B : Finset ℕ} {x y : ℕ}
    (hyA : y∈A) (hxA : x∉A) (hyB : y∈B) (hxB : x∉B) :
    insert x (A.erase y)∩B = A∩insert x (B.erase y) := by
  have hxy : x≠y := fun e => hxA (e ▸ hyA)
  ext z
  by_cases hz : z=x
  · subst z; simp [hxA,hxB]
  · by_cases h : z=y
    · subst z; simp [hxy.symm]
    · simp [hz,h,and_comm,and_assoc]

/-- Simultaneous ordinary shifts preserve every cross-intersection threshold. -/
theorem ordinaryShift_cross {x y : ℕ} {P Q : Finset (Finset ℕ)} {t : ℕ}
    (h : ∀ A∈P, ∀ B∈Q, t≤(A∩B).card) :
    ∀ A∈ordinaryShift x y P, ∀ B∈ordinaryShift x y Q, t≤(A∩B).card := by
  have one {P Q : Finset (Finset ℕ)}
      (h : ∀ A∈P, ∀ B∈Q, t≤(A∩B).card) {A B : Finset ℕ}
      (hA : A∈ordinaryShift x y P) (hn : A∉P) (hBs : B∈ordinaryShift x y Q) (hB : B∈Q) :
      t≤(A∩B).card := by
    obtain ⟨C,hC,hy,hx,rfl⟩ := ordinaryShift_new_source hA hn
    by_cases hv : y∈B → x∈B
    · exact (h C hC B hB).trans (inter_card_le_replacement hy hx hv)
    · push_neg at hv
      have HB : moveLeft x y B∈Q := by
        rcases mem_ordinaryShift.mp hBs with ⟨_,H⟩ | ⟨hn,_⟩
        · exact H
        · exact False.elim (hn hB)
      rw [moveLeft_eq,ite_eq_left hv] at HB
      rw [inter_replacement_mixed hy hx hv.1 hv.2]
      exact h C hC _ HB
  intro A hA B hB
  by_cases ha : A∈P <;> by_cases hb : B∈Q
  · exact h A ha B hb
  · rw [Finset.inter_comm]
    exact one (fun U hU V hV => by rw [Finset.inter_comm]; exact h V hV U hU) hB hb hA ha
  · exact one h hA ha hB hb
  · obtain ⟨C,hC,hyC,hxC,rfl⟩ := ordinaryShift_new_source hA ha
    obtain ⟨D,hD,hyD,hxD,rfl⟩ := ordinaryShift_new_source hB hb
    rw [inter_card_replacement_both hyC hxC hyD hxD]
    exact h C hC D hD

#print axioms ordinaryShift_cross

end HTTrees
