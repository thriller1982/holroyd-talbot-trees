module

public import HTTrees.ExteriorTransitionMeasures

@[expose] public section

namespace HTTrees.Exterior

open ExactCover PowerSeries
open scoped BigOperators PowerSeries

variable {V L : Type*} [Field L] [CharZero L] [LinearOrder V]

section Outside

variable {G : SimpleGraph V} {D C : Finset V} {u : V}

private theorem outsideCover_absent_offSupport (hCu : u∉C) :
    (outsideCoverFaces G D C).filter (fun B => u∉B) = outsideCoverFaces G (D.erase u) C := by
  classical
  have E : D.erase u ∩ C = D∩C := by
    ext x
    simp only [Finset.mem_inter,Finset.mem_erase]
    exact ⟨fun ⟨⟨_,hD⟩,hC⟩ => ⟨hD,hC⟩,
      fun ⟨hD,hC⟩ => ⟨⟨fun e => hCu (e ▸ hC),hD⟩,hC⟩⟩
  ext B
  rw [Finset.mem_filter,mem_outsideCoverFaces,mem_outsideCoverFaces,E]
  constructor
  · rintro ⟨⟨hB,hI,hdom⟩,hu⟩
    exact ⟨fun x hx => Finset.mem_sdiff.mpr
      ⟨Finset.mem_erase.mpr ⟨fun e => hu (e ▸ hx),(Finset.mem_sdiff.mp (hB hx)).1⟩,
        (Finset.mem_sdiff.mp (hB hx)).2⟩,hI,hdom⟩
  · rintro ⟨hB,hI,hdom⟩
    exact ⟨⟨fun x hx => Finset.mem_sdiff.mpr ⟨Finset.mem_of_mem_erase (Finset.mem_sdiff.mp (hB hx)).1,
      (Finset.mem_sdiff.mp (hB hx)).2⟩,hI,hdom⟩,fun h => (Finset.mem_erase.mp
        (Finset.mem_sdiff.mp (hB h)).1).1 rfl⟩

private theorem outsideCover_present_offSupport (hu : u∈D) (hCu : u∉C) :
    (outsideCoverFaces G D C).filter (fun B => u∈B) =
      (outsideCoverFaces G (outsideClosed G D u) C).image (insert u) := by
  classical
  ext B
  rw [Finset.mem_filter,mem_outsideCoverFaces,Finset.mem_image]
  constructor
  · rintro ⟨⟨hB,hI,hdom⟩,hBu⟩
    refine ⟨B.erase u,mem_outsideCoverFaces.mpr
      ⟨?_,hI.mono (Finset.erase_subset _ _),?_⟩,Finset.insert_erase hBu⟩
    · intro x hx
      obtain ⟨hxn,hxB⟩ := Finset.mem_erase.mp hx
      obtain ⟨hxD,hxC⟩ := Finset.mem_sdiff.mp (hB hxB)
      exact Finset.mem_sdiff.mpr
        ⟨mem_outsideClosed.mpr ⟨hxD,hxn,hI hBu hxB hxn.symm⟩,hxC⟩
    · intro x hx
      obtain ⟨hxJ,hxC⟩ := Finset.mem_inter.mp hx
      obtain ⟨y,hy,hxy⟩ := hdom x (Finset.mem_inter.mpr ⟨(mem_outsideClosed.mp hxJ).1,hxC⟩)
      exact ⟨y,Finset.mem_erase.mpr
        ⟨fun e => (mem_outsideClosed.mp hxJ).2.2 (e ▸ hxy.symm),hy⟩,hxy⟩
  · rintro ⟨s,hs,rfl⟩
    obtain ⟨hsD,hsI,hsdom⟩ := mem_outsideCoverFaces.mp hs
    refine ⟨⟨Finset.insert_subset_iff.mpr ⟨Finset.mem_sdiff.mpr ⟨hu,hCu⟩,?_⟩,
      independent_insert_iff.mpr ⟨hsI,?_⟩,?_⟩,Finset.mem_insert_self _ _⟩
    · intro x hx
      have E := Finset.mem_sdiff.mp (hsD hx)
      exact Finset.mem_sdiff.mpr ⟨(mem_outsideClosed.mp E.1).1,E.2⟩
    · intro y hy
      exact (mem_outsideClosed.mp (Finset.mem_sdiff.mp (hsD hy)).1).2.2
    · intro x hx
      obtain ⟨hxD,hxC⟩ := Finset.mem_inter.mp hx
      by_cases h : G.Adj u x
      · exact ⟨u,Finset.mem_insert_self _ _,h.symm⟩
      · have hxJ := mem_outsideClosed.mpr ⟨hxD,fun e : x=u => hCu (e ▸ hxC),h⟩
        obtain ⟨y,hy,hxy⟩ := hsdom x (Finset.mem_inter.mpr ⟨hxJ,hxC⟩)
        exact ⟨y,Finset.mem_insert_of_mem hy,hxy⟩

theorem outsideCoverSeries_delete_offSupport (hu : u∈D) (hCu : u∉C) :
    outsideCoverSeries G D C =
      outsideCoverSeries G (D.erase u) C + X*outsideCoverSeries G (outsideClosed G D u) C := by
  classical
  let F := outsideCoverFaces G (outsideClosed G D u) C
  have huF {B : Finset V} (hB : B∈F) : u∉B := fun h =>
    (mem_outsideClosed.mp (Finset.mem_sdiff.mp ((mem_outsideCoverFaces.mp hB).1 h)).1).2.1 rfl
  have hinj : Set.InjOn (insert u) (↑F : Set (Finset V)) := by
    intro B hB B' hB' e
    simpa only [Finset.erase_insert (huF hB),Finset.erase_insert (huF hB')] using
      congrArg (fun s : Finset V => s.erase u) e
  unfold outsideCoverSeries
  rw [← Finset.sum_filter_add_sum_filter_not (s:=outsideCoverFaces G D C) (p:=fun B => u∈B),
    outsideCover_present_offSupport hu hCu,show ((outsideCoverFaces G D C).filter (fun B => ¬u∈B)) =
      outsideCoverFaces G (D.erase u) C from outsideCover_absent_offSupport hCu,
    add_comm,Finset.sum_image hinj,Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl (fun B hB => by rw [Finset.card_insert_of_notMem (huF hB),pow_succ'])

theorem independent_support_imageSeries_delete [Fintype V] (hu : u∈D) (hCu : u∉C)
    (hC : Independent G C) (a : V → L) (ha : ∀ x∉C, a x=0) (hn : ∀ x∈C, a x≠0) :
    imageSeries G D a = imageSeries G (D.erase u) a + X*imageSeries G (outsideClosed G D u) a := by
  have H (D' : Finset V) := independent_support_homologySeries D' C hC a ha
    (fun x hx => hn x (Finset.mem_inter.mp hx).2)
  have HI := outsideCoverSeries_delete_offSupport (G:=G) hu hCu
  have HZ := independenceSeries_delete G D hu (X : ℤ⟦X⟧)
  have H₀ := (exterior_dimension_defect G D a).1
  have H₁ := (exterior_dimension_defect G (D.erase u) a).1
  have H₂ := (exterior_dimension_defect G (outsideClosed G D u) a).1
  rw [H] at H₀ H₁ H₂
  apply mul_left_cancel₀ (a:=1+X)
  · intro hn
    have Hc := congrArg constantCoeff hn
    simp at Hc
  · rw [mul_add,mul_left_comm _ X,H₁,H₂,H₀,HZ,HI]
    ring

end Outside

noncomputable def branchDeletingDomains (G : SimpleGraph V) (D : Finset V) : List V → List (Finset V)
  | [] => []
  | u::l => outsideClosed G D u :: branchDeletingDomains G (D.erase u) l

theorem independenceSeries_branch_split (G : SimpleGraph V) (D : Finset V) (l : List V)
    (hl : l.Nodup) (hD : ∀ u∈l,u∈D) :
    independenceSeries G D (X : ℤ⟦X⟧) = independenceSeries G (D \ l.toFinset) X +
      X*((branchDeletingDomains G D l).map (fun J => independenceSeries G J (X : ℤ⟦X⟧))).sum := by
  induction l generalizing D with
  | nil =>
    rw [show D \ ([] : List V).toFinset = D from Finset.sdiff_empty]
    simp [branchDeletingDomains]
  | cons u l ih =>
    have hu := hD u List.mem_cons_self
    have hL : ∀ x∈l,x∈D.erase u := fun x hx =>
      Finset.mem_erase.mpr ⟨fun e => (List.nodup_cons.mp hl).1 (e ▸ hx),hD x (List.mem_cons_of_mem _ hx)⟩
    have E : D.erase u \ l.toFinset = D \ (u::l).toFinset := by
      ext w
      simp [Finset.mem_erase,and_assoc,and_left_comm]
    rw [independenceSeries_delete G D hu,ih (D.erase u) (List.nodup_cons.mp hl).2 hL,E]
    simp only [branchDeletingDomains,List.map_cons,List.sum_cons]
    ring

theorem independent_support_imageSeries_branch_split [Fintype V]
    (G : SimpleGraph V) (D C : Finset V) (l : List V)
    (hl : l.Nodup) (hD : ∀ u∈l,u∈D) (hL : ∀ u∈l,u∉C) (hC : Independent G C)
    (a : V → L) (ha : ∀ x∉C, a x=0) (hn : ∀ x∈C, a x≠0) :
    imageSeries G D a = imageSeries G (D \ l.toFinset) a +
      X*((branchDeletingDomains G D l).map (fun J => imageSeries G J a)).sum := by
  induction l generalizing D with
  | nil =>
    rw [show D \ ([] : List V).toFinset = D from Finset.sdiff_empty]
    simp [branchDeletingDomains]
  | cons u l ih =>
    have hu := hD u List.mem_cons_self
    have hL' : ∀ x∈l,x∈D.erase u := fun x hx =>
      Finset.mem_erase.mpr ⟨fun e => (List.nodup_cons.mp hl).1 (e ▸ hx),hD x (List.mem_cons_of_mem _ hx)⟩
    have E : D.erase u \ l.toFinset = D \ (u::l).toFinset := by
      ext w
      simp [Finset.mem_erase,and_assoc,and_left_comm]
    rw [independent_support_imageSeries_delete hu (hL u List.mem_cons_self) hC a ha hn,
      ih (D.erase u) (List.nodup_cons.mp hl).2 hL' (fun x hx => hL x (List.mem_cons_of_mem _ hx)),E]
    simp only [branchDeletingDomains,List.map_cons,List.sum_cons]
    ring

#print axioms independenceSeries_branch_split
#print axioms independent_support_imageSeries_branch_split

end HTTrees.Exterior
