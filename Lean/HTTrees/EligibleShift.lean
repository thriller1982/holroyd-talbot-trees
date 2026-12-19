module

public import HTTrees.EligibleColexInitialShadow

@[expose] public section

namespace HTTrees

open Finset Finset.Colex UV
open scoped FinsetFamily

variable {n : ℕ}

theorem eligible_singleShift_preserves {D B x : Finset (Fin n)} {s : ℕ} {a b : Fin n}
    (ha : a∈D) (hab : a<b)
    (hB : ∀ i∈B,∀ j∈D,j<i → j∈B)
    (hx : x∈eligibleSets D B s) :
    UV.compress {a} {b} x∈eligibleSets D B s := by
  obtain ⟨H,Z⟩ := Finset.mem_filter.mp hx
  obtain ⟨z,hz⟩ := Z
  obtain ⟨hxD,hxS⟩ := Finset.mem_powersetCard.mp H
  obtain ⟨zx,zB⟩ := Finset.mem_inter.mp hz
  classical
  by_cases h : Disjoint ({a} : Finset (Fin n)) x ∧ ({b} : Finset (Fin n))⊆x
  · have K := UV.compress_of_disjoint_of_le h.1 h.2
    have d : ({a} : Finset (Fin n)).card=({b} : Finset (Fin n)).card := by simp
    have card := (UV.card_compress d x).trans hxS
    refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_,card⟩,?_⟩
    · rw [K]
      exact Finset.sdiff_subset.trans (Finset.union_subset hxD (Finset.singleton_subset_iff.mpr ha))
    · rw [K]
      by_cases e : z=b
      · have A := hB b (e ▸ zB) a ha hab
        exact ⟨a,Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_union.mpr (Or.inr (Finset.mem_singleton_self _)),by simpa using hab.ne⟩,A⟩⟩
      · exact ⟨z,Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr
          ⟨Finset.mem_union.mpr (Or.inl zx),by simpa using e⟩,zB⟩⟩
  · unfold UV.compress
    rwa [if_neg h]

theorem eligible_family_singleShift {D B : Finset (Fin n)} {F : Finset (Finset (Fin n))}
    {s : ℕ} {a b : Fin n} (ha : a∈D) (hab : a<b)
    (hB : ∀ i∈B,∀ j∈D,j<i → j∈B) (hF : F⊆eligibleSets D B s) :
    𝓒 {a} {b} F⊆eligibleSets D B s := by
  intro t ht
  rcases UV.mem_compression.mp ht with ⟨h,_⟩|⟨_,x,h,rfl⟩
  · exact hF h
  · exact eligible_singleShift_preserves ha hab hB (hF h)

theorem eligible_family_singleShift_shadow_le (F : Finset (Finset (Fin n))) (a b : Fin n) :
    (shadow (𝓒 {a} {b} F)).card≤(shadow F).card := by
  apply UV.card_shadow_compression_le
  intro x hx
  obtain rfl := Finset.mem_singleton.mp hx
  refine ⟨b,Finset.mem_singleton_self _,?_⟩
  simp only [Finset.erase_singleton]
  exact UV.isCompressed_self _ _

/-- Same colex potential used for ordinary Kruskal--Katona compression,
with no conditions on the family other than finiteness. -/
def eligibleFamilyMeasure (F : Finset (Finset (Fin n))) : ℕ := ∑ x∈F,∑ a∈x,2^(a : ℕ)

theorem eligible_family_singleShift_measure_lt (F : Finset (Finset (Fin n))) {a b : Fin n}
    (hab : a<b) (h : 𝓒 {a} {b} F≠F) :
    eligibleFamilyMeasure (𝓒 {a} {b} F)<eligibleFamilyMeasure F := by
  classical
  let U : Finset (Fin n) := {a}
  let V : Finset (Fin n) := {b}
  change 𝓒 U V F≠F at h
  change eligibleFamilyMeasure (𝓒 U V F)<eligibleFamilyMeasure F
  rw [compression] at h ⊢
  have q : ∀ Q ∈ {A ∈ F | compress U V A ∉ F}, compress U V Q ≠ Q := by grind
  have uA : {A ∈ F | compress U V A ∈ F} ∪ {A ∈ F | compress U V A ∉ F} = F :=
    filter_union_filter_not_eq _ _
  have ne₂ : {A ∈ F | compress U V A ∉ F}.Nonempty := by
    contrapose! h
    rw [filter_image, h, image_empty, union_empty]
    rwa [h, union_empty] at uA
  rw [eligibleFamilyMeasure,eligibleFamilyMeasure,sum_union compress_disjoint]
  conv_rhs => rw [← uA]
  rw [sum_union (disjoint_filter_filter_not _ _ _), add_lt_add_iff_left, filter_image,
    sum_image compress_injOn]
  refine sum_lt_sum_of_nonempty ne₂ fun A hA ↦ ?_
  simp_rw [← sum_image Fin.val_injective.injOn]
  rw [geomSum_lt_geomSum_iff_toColex_lt_toColex le_rfl,
    toColex_image_lt_toColex_image Fin.val_strictMono]
  have u0 : U.Nonempty := by simp [U]
  have v0 : V.Nonempty := by simp [V]
  have l : U.max' u0<V.max' v0 := by simpa [U,V] using hab
  exact toColex_compress_lt_toColex l (q _ hA)

theorem exists_eligible_shifted_minimizer {D B : Finset (Fin n)} {F : Finset (Finset (Fin n))}
    {s : ℕ} (hB : ∀ i∈B,∀ j∈D,j<i → j∈B) (hF : F⊆eligibleSets D B s) :
    ∃ G : Finset (Finset (Fin n)), G⊆eligibleSets D B s ∧ G.card=F.card ∧
      (shadow G).card≤(shadow F).card ∧
      ∀ a∈D,∀ b, a<b → IsCompressed {a} {b} G := by
  classical
  let S := (Finset.univ : Finset (Finset (Finset (Fin n)))).filter
    (fun G => G⊆eligibleSets D B s ∧ G.card=F.card ∧ (shadow G).card≤(shadow F).card)
  have fS : F∈S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hF,rfl,le_rfl⟩
  obtain ⟨G,hG,hMin⟩ := Finset.exists_min_image S eligibleFamilyMeasure ⟨F,fS⟩
  obtain ⟨_,S₁,S₂,S₃⟩ := Finset.mem_filter.mp hG
  refine ⟨G,S₁,S₂,S₃,?_⟩
  intro a ha b hab
  by_contra! h
  have E : 𝓒 {a} {b} G∈S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    eligible_family_singleShift ha hab hB S₁,
    (UV.card_compression _ _ _).trans S₂,(eligible_family_singleShift_shadow_le G a b).trans S₃⟩
  exact (not_lt_of_ge (hMin _ E)) (eligible_family_singleShift_measure_lt G hab h)

#print axioms exists_eligible_shifted_minimizer

end HTTrees
