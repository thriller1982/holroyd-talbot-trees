module

public import HTTrees.SpectralSupportPartition

@[expose] public section

namespace HTTrees.Exterior

open ForestAnalytic
open scoped BigOperators PowerSeries

variable {V : Type} [LinearOrder V] [Fintype V] {G : SimpleGraph V}

namespace SpectralSupportChoice
variable (S : SpectralSupportChoice G)

theorem support_partition_fiber {E : Finset V} (hE : E∈independentFaces G S.Y) {R : Type*}
    [CommSemiring R] (z : R) :
    (∑ C∈(independentFaces G Finset.univ).filter (fun C=>C∩S.Y=E), z^C.card) =
      z^E.card * independenceSeries G (S.residual E) z * (1+z)^(S.Y.card-E.card) := by
  classical
  obtain ⟨hEY,_⟩ := mem_independentFaces.mp hE
  let L := S.availableLeaves E
  let T := independentFaces G (S.residual E) ×ˢ L.powerset
  have H (A B : Finset V) (hA : A∈independentFaces G (S.residual E)) (hB : B∈L.powerset) :
      E∪A∪B∈(independentFaces G Finset.univ).filter (fun C=>C∩S.Y=E) := by
    refine Finset.mem_filter.mpr ⟨mem_independentFaces.mpr
      ⟨Finset.subset_univ _,S.partition_union_independent hE hA (Finset.mem_powerset.mp hB)⟩,?_⟩
    ext x
    simp only [Finset.mem_inter,Finset.mem_union]
    constructor
    · rintro ⟨(h|h)|h,hy⟩
      · exact h
      · exact (Finset.disjoint_left.mp (S.residual_disjoint_supports E) ((mem_independentFaces.mp hA).1 h) hy).elim
      · exact (Finset.disjoint_left.mp S.leaf_disjoint hy
          (S.availableLeaves_sub E (Finset.mem_powerset.mp hB h))).elim
    · exact fun h=>⟨Or.inl (Or.inl h),hEY h⟩
  have Hcard (A B : Finset V) (hA : A∈independentFaces G (S.residual E)) (hB : B∈L.powerset) :
      (E∪A∪B).card=E.card+A.card+B.card := by
    have da := (S.residual_disjoint_supports E).symm.mono hEY (mem_independentFaces.mp hA).1
    have hb := (Finset.mem_powerset.mp hB).trans (S.availableLeaves_sub E)
    have dl := Finset.disjoint_union_left.mpr ⟨S.leaf_disjoint.mono hEY hb,
      (S.residual_disjoint_leaves E).mono (mem_independentFaces.mp hA).1 hb⟩
    rw [Finset.card_union_of_disjoint dl,Finset.card_union_of_disjoint da]
  have EA (A B : Finset V) (hA : A∈independentFaces G (S.residual E)) (hB : B∈L.powerset) :
      (E∪A∪B)∩S.residual E=A := by
    have ha := (mem_independentFaces.mp hA).1
    have hb := (Finset.mem_powerset.mp hB).trans (S.availableLeaves_sub E)
    ext x
    simp only [Finset.mem_inter,Finset.mem_union]
    constructor
    · rintro ⟨(h|h)|h,hr⟩
      · exact (Finset.disjoint_left.mp (S.residual_disjoint_supports E) hr (hEY h)).elim
      · exact h
      · exact (Finset.disjoint_left.mp (S.residual_disjoint_leaves E) hr (hb h)).elim
    · exact fun h=>⟨Or.inl (Or.inr h),ha h⟩
  have EB (A B : Finset V) (hA : A∈independentFaces G (S.residual E)) (hB : B∈L.powerset) :
      (E∪A∪B)∩L=B := by
    have ha := (mem_independentFaces.mp hA).1
    ext x
    simp only [Finset.mem_inter,Finset.mem_union]
    constructor
    · rintro ⟨(h|h)|h,hr⟩
      · exact (Finset.disjoint_left.mp S.leaf_disjoint (hEY h) (S.availableLeaves_sub E hr)).elim
      · exact (Finset.disjoint_left.mp (S.residual_disjoint_leaves E) (ha h) (S.availableLeaves_sub E hr)).elim
      · exact h
    · exact fun h=>⟨Or.inr h,Finset.mem_powerset.mp hB h⟩
  have F : (∑ C∈T,z^(E.card+C.1.card+C.2.card)) =
      (∑ C∈(independentFaces G Finset.univ).filter (fun C=>C∩S.Y=E), z^C.card) := by
    apply Finset.sum_bij (fun C _=>E∪C.1∪C.2)
    · intro C hC
      obtain ⟨ha,hb⟩ := Finset.mem_product.mp hC
      exact H _ _ ha hb
    · intro C hC D hD eq
      obtain ⟨ha,hb⟩ := Finset.mem_product.mp hC
      obtain ⟨ga,gb⟩ := Finset.mem_product.mp hD
      exact Prod.ext ((EA _ _ ha hb).symm.trans ((congrArg (·∩S.residual E) eq).trans (EA _ _ ga gb)))
        ((EB _ _ ha hb).symm.trans ((congrArg (·∩L) eq).trans (EB _ _ ga gb)))
    · intro C hC
      obtain ⟨hCD,hE'⟩ := Finset.mem_filter.mp hC
      let A := C∩S.residual E
      let B := C∩L
      have hCI := (mem_independentFaces.mp hCD).2
      refine ⟨(A,B),Finset.mem_product.mpr ⟨mem_independentFaces.mpr ⟨Finset.inter_subset_right,
        hCI.mono Finset.inter_subset_left⟩,Finset.mem_powerset.mpr Finset.inter_subset_right⟩,?_⟩
      ext x
      simp only [Finset.mem_union,A,B,Finset.mem_inter]
      constructor
      · rintro ((he|⟨hc,_⟩)|⟨hc,_⟩)
        · exact Finset.inter_subset_left (hE'.symm ▸ he)
        · exact hc
        · exact hc
      · intro hc
        by_cases hy : x∈S.Y
        · exact Or.inl (Or.inl (hE' ▸ Finset.mem_inter.mpr ⟨hc,hy⟩))
        · by_cases hl : x∈S.Y.image S.leaf
          · obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hl
            have nv : v∉E := fun h=>hCI hc (Finset.inter_subset_left (hE'.symm ▸ h))
              (S.privateLeaf v hv).1.ne (S.privateLeaf v hv).1
            exact Or.inr ⟨hc,Finset.mem_image.mpr ⟨v,Finset.mem_sdiff.mpr ⟨hv,nv⟩,rfl⟩⟩
          · refine Or.inl (Or.inr ⟨hc,Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr
                ⟨Finset.mem_univ _,fun h=>(Finset.mem_union.mp h).elim hy hl⟩,?_⟩⟩)
            intro v hv ha
            exact hCI (Finset.inter_subset_left (hE'.symm ▸ hv)) hc ha.ne ha
    · intro C hC
      obtain ⟨ha,hb⟩ := Finset.mem_product.mp hC
      rw [Hcard _ _ ha hb]
  rw [←F]
  have P : ∑ B∈L.powerset,z^B.card = (1+z)^L.card := by
    simpa [add_comm z 1] using (Finset.prod_add (fun _ : V=>z) (fun _ : V=>(1:R)) L).symm
  rw [Finset.sum_product]
  simp only [pow_add,← Finset.mul_sum]
  rw [P,show L.card=S.Y.card-E.card by have := S.availableLeaves_card hEY; dsimp [L]; omega,
    independenceSeries]
  simp only [Finset.mul_sum,Finset.sum_mul]

theorem support_independence_series {R : Type*} [CommSemiring R] (z : R) :
    independenceSeries G Finset.univ z =
      ∑ E∈independentFaces G S.Y,
        z^E.card*independenceSeries G (S.residual E) z*(1+z)^(S.Y.card-E.card) := by
  classical
  have M (C : Finset V) (hC : C∈independentFaces G Finset.univ) : C∩S.Y∈independentFaces G S.Y :=
    mem_independentFaces.mpr ⟨Finset.inter_subset_right,(mem_independentFaces.mp hC).2.mono Finset.inter_subset_left⟩
  rw [independenceSeries,← Finset.sum_fiberwise_of_maps_to M]
  apply Finset.sum_congr rfl
  intro E hE
  exact S.support_partition_fiber hE z

#print axioms SpectralSupportChoice.support_independence_series
end SpectralSupportChoice
end HTTrees.Exterior
