module

public import HTTrees.ExteriorIndependentSupportHomology
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section

namespace HTTrees.Exterior

open ExactCover PowerSeries
open scoped BigOperators PowerSeries

variable {L V : Type*} [Field L] [CharZero L] [LinearOrder V]

noncomputable def outsideCoverFaces (G : SimpleGraph V) (D C : Finset V) : Finset (Finset V) := by
  classical
  exact (independentFaces G (D \ C)).filter (fun B => maskedDomain G D C B=∅)

theorem mem_outsideCoverFaces {G : SimpleGraph V} {D C B : Finset V} :
    B∈outsideCoverFaces G D C ↔ B⊆D \ C ∧ Independent G B ∧
      ∀ x∈D∩C, ∃ y∈B, G.Adj x y := by
  classical
  rw [outsideCoverFaces,Finset.mem_filter,mem_independentFaces]
  have E : maskedDomain G D C B=∅ ↔ ∀ x∈D∩C, ∃ y∈B, G.Adj x y := by
    rw [Finset.eq_empty_iff_forall_notMem]
    simp only [mem_maskedDomain,Finset.mem_inter]
    push Not
    tauto
  rw [E,and_assoc]

theorem mem_outsideCoverFaces_of_subset {G : SimpleGraph V} {D C B : Finset V} (hC : C⊆D) :
    B∈outsideCoverFaces G D C ↔ B⊆D \ C ∧ Independent G B ∧ ∀ x∈C, ∃ y∈B, G.Adj x y := by
  rw [mem_outsideCoverFaces,Finset.inter_eq_right.mpr hC]

theorem dominatingOutsideFaces_filter (G : SimpleGraph V) (D C : Finset V) (k : ℕ) :
    dominatingOutsideFaces G D C k = (outsideCoverFaces G D C).filter (fun B => B.card=k) := by
  classical
  ext s
  simp only [dominatingOutsideFaces,outsideCoverFaces,degreeFaces,Finset.mem_filter]
  tauto

noncomputable def outsideCoverSeries (G : SimpleGraph V) (D C : Finset V) : ℤ⟦X⟧ :=
  ∑ B∈outsideCoverFaces G D C, X ^ B.card

theorem coeff_outsideCoverSeries (G : SimpleGraph V) (D C : Finset V) (k : ℕ) :
    coeff k (outsideCoverSeries G D C) = (dominatingOutsideFaces G D C k).card := by
  classical
  rw [dominatingOutsideFaces_filter]
  simp only [outsideCoverSeries,map_sum,coeff_X_pow,Finset.card_filter,eq_comm (a:=k)]
  push_cast
  rfl

theorem independent_support_homologySeries [Fintype V] {G : SimpleGraph V} (D C : Finset V)
    (hC : Independent G C) (a : V → L) (ha : ∀ x∉C, a x=0) (hn : ∀ x∈D∩C, a x≠0) :
    homologySeries G D a = outsideCoverSeries G D C := by
  letI : Module.Finite L (E L V) := Module.Finite.of_basis faceBasis
  have E := cycleSeries_eq_image_add_homology G D a
  ext k
  have H := congrArg (coeff k) E
  rw [map_add,cycleSeries,imageSeries,coeff_mk,coeff_mk,
    independent_support_cycle_eq_sup D C hC a ha hn] at H
  have HE := Submodule.finrank_sup_add_finrank_inf_eq
    (FirstImage (contraction a) (degreeSpace G D (k+1))) (faceSpan (K:=L) (dominatingOutsideFaces G D C k))
  rw [(independent_support_dominating_disjoint D C a ha k).eq_bot,finrank_bot,add_zero,
    Module.finrank_eq_card_basis (faceSpanBasis (L:=L) (dominatingOutsideFaces G D C k)),Fintype.card_coe] at HE
  let I := FirstImage (contraction a) (degreeSpace G D (k+1))
  let Cₖ := dominatingOutsideFaces G D C k
  change (Module.finrank L ↥(I ⊔ faceSpan Cₖ) : ℤ) =
    (Module.finrank L I : ℤ) + coeff k (homologySeries G D a) at H
  have E' : (Module.finrank L ↥(I ⊔ faceSpan Cₖ) : ℤ) =
    (Module.finrank L I : ℤ) + (Cₖ.card : ℤ) := by exact_mod_cast HE
  rw [coeff_outsideCoverSeries]
  change coeff k (homologySeries G D a) = (Cₖ.card : ℤ)
  exact (add_left_cancel (H.symm.trans E'))

section Transition

variable {G : SimpleGraph V} {D C : Finset V} {v : V}

/-- Before adding v to the support, the absent-v masks are exactly those in
the deletion, provided v has no neighbor in the fixed support. -/
theorem outsideCoverFaces_absent (hC : C⊆outsideClosed G D v) :
    (outsideCoverFaces G D C).filter (fun B => v∉B) = outsideCoverFaces G (D.erase v) C := by
  classical
  have hCD : C⊆D := fun x hx => (mem_outsideClosed.mp (hC hx)).1
  have hCH : C⊆D.erase v := fun x hx =>
    Finset.mem_erase.mpr ⟨(mem_outsideClosed.mp (hC hx)).2.1,hCD hx⟩
  ext B
  rw [Finset.mem_filter,mem_outsideCoverFaces_of_subset hCD,mem_outsideCoverFaces_of_subset hCH]
  constructor
  · rintro ⟨⟨hB,hI,hdom⟩,hv⟩
    exact ⟨fun x hx => Finset.mem_sdiff.mpr
      ⟨Finset.mem_erase.mpr ⟨fun e => hv (e ▸ hx),(Finset.mem_sdiff.mp (hB hx)).1⟩,
        (Finset.mem_sdiff.mp (hB hx)).2⟩,hI,hdom⟩
  · rintro ⟨hB,hI,hdom⟩
    exact ⟨⟨fun x hx => Finset.mem_sdiff.mpr ⟨Finset.mem_of_mem_erase (Finset.mem_sdiff.mp (hB hx)).1,
      (Finset.mem_sdiff.mp (hB hx)).2⟩,hI,hdom⟩,fun h => (Finset.mem_erase.mp
        (Finset.mem_sdiff.mp (hB h)).1).1 rfl⟩

theorem outsideCoverFaces_present (hv : v∈D) (hC : C⊆outsideClosed G D v) :
    (outsideCoverFaces G D C).filter (fun B => v∈B) =
      (outsideCoverFaces G (outsideClosed G D v) C).image (insert v) := by
  classical
  have hCD : C⊆D := fun x hx => (mem_outsideClosed.mp (hC hx)).1
  have hvC : v∉C := fun h => (mem_outsideClosed.mp (hC h)).2.1 rfl
  ext B
  rw [Finset.mem_filter,mem_outsideCoverFaces_of_subset hCD,Finset.mem_image]
  constructor
  · rintro ⟨⟨hB,hI,hdom⟩,hBv⟩
    refine ⟨B.erase v,mem_outsideCoverFaces_of_subset hC |>.mpr
      ⟨?_,hI.mono (Finset.erase_subset _ _),?_⟩,Finset.insert_erase hBv⟩
    · intro x hx
      obtain ⟨hxn,hxB⟩ := Finset.mem_erase.mp hx
      obtain ⟨hxD,hxC⟩ := Finset.mem_sdiff.mp (hB hxB)
      exact Finset.mem_sdiff.mpr
        ⟨mem_outsideClosed.mpr ⟨hxD,hxn,hI hBv hxB hxn.symm⟩,hxC⟩
    · intro x hx
      obtain ⟨y,hy,hxy⟩ := hdom x hx
      exact ⟨y,Finset.mem_erase.mpr
        ⟨fun e => (mem_outsideClosed.mp (hC hx)).2.2 (e ▸ hxy.symm),hy⟩,hxy⟩
  · rintro ⟨s,hs,rfl⟩
    obtain ⟨hsD,hsI,hsdom⟩ := (mem_outsideCoverFaces_of_subset hC).mp hs
    refine ⟨⟨Finset.insert_subset_iff.mpr ⟨Finset.mem_sdiff.mpr ⟨hv,hvC⟩,?_⟩,
      independent_insert_iff.mpr ⟨hsI,?_⟩,?_⟩,Finset.mem_insert_self _ _⟩
    · intro x hx
      have E := Finset.mem_sdiff.mp (hsD hx)
      exact Finset.mem_sdiff.mpr ⟨(mem_outsideClosed.mp E.1).1,E.2⟩
    · intro y hy
      exact (mem_outsideClosed.mp (Finset.mem_sdiff.mp (hsD hy)).1).2.2
    · intro x hx
      obtain ⟨y,hy,hxy⟩ := hsdom x hx
      exact ⟨y,Finset.mem_insert_of_mem hy,hxy⟩

/-- After adding v, masks avoid v and have to dominate it. These are precisely
the masks in its deletion outside the closed-neighborhood deletion. -/
theorem outsideCoverFaces_after_add (hv : v∈D) (hC : C⊆outsideClosed G D v) :
    outsideCoverFaces G D (insert v C) =
      outsideCoverFaces G (D.erase v) C \ outsideCoverFaces G (outsideClosed G D v) C := by
  classical
  have hCD : C⊆D := fun x hx => (mem_outsideClosed.mp (hC hx)).1
  have hCH : C⊆D.erase v := fun x hx =>
    Finset.mem_erase.mpr ⟨(mem_outsideClosed.mp (hC hx)).2.1,hCD hx⟩
  ext B
  rw [mem_outsideCoverFaces_of_subset (Finset.insert_subset_iff.mpr ⟨hv,hCD⟩),
    Finset.mem_sdiff,mem_outsideCoverFaces_of_subset hCH,mem_outsideCoverFaces_of_subset hC]
  have E : D \ insert v C = D.erase v \ C := by ext x; simp [and_assoc,and_left_comm]
  rw [E]
  constructor
  · rintro ⟨hB,hI,hdom⟩
    refine ⟨⟨hB,hI,fun x hx => hdom x (Finset.mem_insert_of_mem hx)⟩,?_⟩
    intro he
    obtain ⟨y,hy,e⟩ := hdom v (Finset.mem_insert_self _ _)
    exact (mem_outsideClosed.mp (Finset.mem_sdiff.mp (he.1 hy)).1).2.2 e
  · rintro ⟨⟨hB,hI,hdom⟩,hnJ⟩
    refine ⟨hB,hI,?_⟩
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · by_contra hn
      apply hnJ
      refine ⟨?_,hI,hdom⟩
      intro y hy
      obtain ⟨hy',hyn⟩ := Finset.mem_sdiff.mp (hB hy)
      obtain ⟨hneq,hyD⟩ := Finset.mem_erase.mp hy'
      exact Finset.mem_sdiff.mpr ⟨mem_outsideClosed.mpr
        ⟨hyD,hneq,fun e => hn ⟨y,hy,e⟩⟩,hyn⟩
    · exact hdom x hx

theorem outsideCoverSeries_before_add (hv : v∈D) (hC : C⊆outsideClosed G D v) :
    outsideCoverSeries G D C =
      outsideCoverSeries G (D.erase v) C + X*outsideCoverSeries G (outsideClosed G D v) C := by
  classical
  let F := outsideCoverFaces G (outsideClosed G D v) C
  have hvF {B : Finset V} (hB : B∈F) : v∉B := fun h =>
    (mem_outsideClosed.mp (Finset.mem_sdiff.mp ((mem_outsideCoverFaces_of_subset hC).mp hB |>.1 h)).1).2.1 rfl
  have hinj : Set.InjOn (insert v) (↑F : Set (Finset V)) := by
    intro B hB B' hB' e
    simpa only [Finset.erase_insert (hvF hB),Finset.erase_insert (hvF hB')] using
      congrArg (fun s : Finset V => s.erase v) e
  unfold outsideCoverSeries
  rw [← Finset.sum_filter_add_sum_filter_not (s:=outsideCoverFaces G D C) (p:=fun B => v∈B),
    outsideCoverFaces_present hv hC,show ((outsideCoverFaces G D C).filter (fun B => ¬v∈B)) =
      outsideCoverFaces G (D.erase v) C from outsideCoverFaces_absent hC,
    add_comm,Finset.sum_image hinj,Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl (fun B hB => by rw [Finset.card_insert_of_notMem (hvF hB),pow_succ'])

theorem outsideCoverSeries_after_add (hv : v∈D) (hC : C⊆outsideClosed G D v) :
    outsideCoverSeries G D (insert v C) =
      outsideCoverSeries G (D.erase v) C - outsideCoverSeries G (outsideClosed G D v) C := by
  classical
  have hCH : C⊆D.erase v := fun x hx =>
    Finset.mem_erase.mpr ⟨(mem_outsideClosed.mp (hC hx)).2.1,(mem_outsideClosed.mp (hC hx)).1⟩
  have hjh : outsideCoverFaces G (outsideClosed G D v) C⊆outsideCoverFaces G (D.erase v) C := by
    intro B h
    obtain ⟨hB,hI,hdom⟩ := (mem_outsideCoverFaces_of_subset hC).mp h
    exact (mem_outsideCoverFaces_of_subset hCH).mpr
      ⟨fun x hx => by
        obtain ⟨hxy,hn⟩ := Finset.mem_sdiff.mp (hB hx)
        obtain ⟨hxD,hxN,_⟩ := mem_outsideClosed.mp hxy
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hxN,hxD⟩,hn⟩,hI,hdom⟩
  simp only [outsideCoverSeries,outsideCoverFaces_after_add hv hC]
  exact eq_sub_of_add_eq (Finset.sum_sdiff hjh)

/-- Actual homology contributions across an independent-support transition:
before addition they are H + zJ, and afterward H − J. -/
theorem independent_support_transition_homology [Fintype V] (hv : v∈D)
    (hC : C⊆outsideClosed G D v) (hCI : Independent G C)
    (a b : V → L) (ha : ∀ x∉C, a x=0) (han : ∀ x∈C, a x≠0)
    (hb : ∀ x∉insert v C, b x=0) (hbn : ∀ x∈insert v C, b x≠0) :
    (homologySeries G D a =
      homologySeries G (D.erase v) a + X*homologySeries G (outsideClosed G D v) a) ∧
    (homologySeries G D b =
      homologySeries G (D.erase v) a - homologySeries G (outsideClosed G D v) a) := by
  have E (A : Finset V) : homologySeries G A a = outsideCoverSeries G A C :=
    independent_support_homologySeries A C hCI a ha (fun _ hx => han _ (Finset.mem_inter.mp hx).2)
  have HI : Independent G (insert v C) :=
    independent_insert_iff.mpr ⟨hCI,fun x hx => (mem_outsideClosed.mp (hC hx)).2.2⟩
  have H := independent_support_homologySeries D (insert v C) HI b hb
    (fun _ hx => hbn _ (Finset.mem_inter.mp hx).2)
  rw [E D,E (D.erase v),E (outsideClosed G D v),H]
  exact ⟨outsideCoverSeries_before_add hv hC,outsideCoverSeries_after_add hv hC⟩

end Transition

#print axioms independent_support_homologySeries
#print axioms outsideCoverSeries_before_add
#print axioms outsideCoverSeries_after_add
#print axioms independent_support_transition_homology

end HTTrees.Exterior
