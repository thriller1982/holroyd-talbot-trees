module

public import HTTrees.SpectralBiregular
public import HTTrees.SpectralDisjointAdjoint

@[expose] public section

namespace HTTrees

open scoped BigOperators
variable {V : Type*} [DecidableEq V]

/-- At complementary sizes plus one, meeting in one point means taking
the entire complement and one point of the fixed set. -/
theorem one_intersection_slice_image (U A : Finset V) (k : ℕ) (hA : A⊆U)
    (hk : k+A.card=U.card+1) :
    (U.powersetCard k).filter (fun B=>(A∩B).card=1) = A.image (fun z=>insert z (U \ A)) := by
  ext B
  simp only [Finset.mem_filter,Finset.mem_powersetCard,Finset.mem_image]
  constructor
  · rintro ⟨⟨hBU,hBk⟩,hAB⟩
    obtain ⟨z,hz⟩ := Finset.card_eq_one.mp hAB
    have hz' := Finset.mem_inter.mp (show z∈A∩B by simp [hz])
    have hsub : B\A ⊆ U\A := by
      intro x hx
      obtain ⟨hB,hA⟩ := Finset.mem_sdiff.mp hx
      exact Finset.mem_sdiff.mpr ⟨hBU hB,hA⟩
    have Ec : (B\A).card = (U\A).card := by
      have E := Finset.card_sdiff_add_card_inter B A
      rw [Finset.inter_comm B A,hAB,hBk] at E
      rw [Finset.card_sdiff_of_subset hA]
      omega
    have E := Finset.eq_of_subset_of_card_le hsub Ec.ge
    refine ⟨z,hz'.1,?_⟩
    rw [← E]
    ext x
    simp only [Finset.mem_insert,Finset.mem_sdiff]
    constructor
    · rintro (rfl | h)
      · exact hz'.2
      · exact h.1
    · intro hx
      by_cases h : x∈A
      · left
        have hh : x∈A∩B := Finset.mem_inter.mpr ⟨h,hx⟩
        simpa [hz] using hh
      · exact Or.inr ⟨hx,h⟩
  · rintro ⟨z,hz,rfl⟩
    refine ⟨⟨Finset.insert_subset_iff.mpr ⟨hA hz,Finset.sdiff_subset⟩,?_⟩,?_⟩
    · rw [Finset.card_insert_of_notMem (by simp [hz]),Finset.card_sdiff_of_subset hA]
      have := Finset.card_le_card hA
      omega
    · have E : A∩insert z (U\A)={z} := by
        ext x
        constructor
        · intro hx
          obtain ⟨hx,hx'⟩ := Finset.mem_inter.mp hx
          rcases Finset.mem_insert.mp hx' with rfl|hs
          · simp
          · exact ((Finset.mem_sdiff.mp hs).2 hx).elim
        · intro h
          obtain rfl := Finset.mem_singleton.mp h
          simp [hz]
      simp [E]

theorem one_intersection_slice_card (U A : Finset V) (k : ℕ) (hA : A⊆U)
    (hk : k+A.card=U.card+1) :
    ((U.powersetCard k).filter (fun B=>(A∩B).card=1)).card=A.card := by
  rw [one_intersection_slice_image U A k hA hk,Finset.card_image_of_injOn]
  intro z hz x hx He
  by_contra hn
  change insert z (U\A)=insert x (U\A) at He
  have H := Finset.mem_insert_self z (U\A)
  rw [He] at H
  exact ((Finset.mem_sdiff.mp ((Finset.mem_insert.mp H).resolve_left hn)).2 hz)

#print axioms one_intersection_slice_card
end HTTrees
