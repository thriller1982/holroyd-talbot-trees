module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Card

@[expose] public section

namespace HTTrees

variable {α : Type*} [DecidableEq α]

theorem count_one_element_extensions (D S : Finset α) (hS : S⊆D) :
    (((D.powersetCard (S.card+1)).filter (fun T => S⊆T)).card)=D.card-S.card := by
  classical
  have H (a : α) (ha : a∈D\S) : a∉S := (Finset.mem_sdiff.mp ha).2
  have E : (D.powersetCard (S.card+1)).filter (fun T => S⊆T)=
      (D\S).image (fun a => insert a S) := by
    ext T
    rw [Finset.mem_filter,Finset.mem_powersetCard,Finset.mem_image]
    constructor
    · rintro ⟨⟨hD,hK⟩,hST⟩
      obtain ⟨a,ha⟩ := Finset.card_eq_one.mp (by rw [Finset.card_sdiff_of_subset hST,hK]; omega :
        (T\S).card=1)
      have ha' : a∈T\S := by rw [ha]; simp
      have haD := Finset.mem_sdiff.mp ha'
      exact ⟨a,Finset.mem_sdiff.mpr ⟨hD haD.1,haD.2⟩,by
        rw [← Finset.singleton_union,← ha]; exact Finset.sdiff_union_of_subset hST⟩
    · rintro ⟨a,ha,rfl⟩
      exact ⟨⟨Finset.insert_subset_iff.mpr ⟨(Finset.mem_sdiff.mp ha).1,hS⟩,
        Finset.card_insert_of_notMem (H a ha)⟩,Finset.subset_insert _ _⟩
  rw [E,Finset.card_image_of_injOn,Finset.card_sdiff_of_subset hS]
  exact fun a ha b hb eq => by
    have K : a∈insert b S := eq ▸ Finset.mem_insert_self _ _
    exact (Finset.mem_insert.mp K).resolve_right (H a ha)

theorem count_one_element_predecessors (D S : Finset α) (hS : S⊆D) (h0 : 0<S.card) :
    (((D.powersetCard (S.card-1)).filter (fun T => T⊆S)).card)=S.card := by
  have H : ((D.powersetCard (S.card-1)).filter (fun T => T⊆S))=S.powersetCard (S.card-1) := by
    ext T
    simp only [Finset.mem_filter,Finset.mem_powersetCard]
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨h.1.trans hS,h.2⟩,h.1⟩⟩
  rw [H,Finset.card_powersetCard,← Nat.choose_symm (by omega : S.card-1≤S.card),
    show S.card-(S.card-1)=1 by omega,Nat.choose_one_right]

#print axioms count_one_element_extensions
#print axioms count_one_element_predecessors

end HTTrees
