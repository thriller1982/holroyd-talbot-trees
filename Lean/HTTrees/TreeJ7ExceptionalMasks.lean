module

public import HTTrees.ExteriorIndependentSupportSeries
public import HTTrees.TreeLeafCompression

@[expose] public section

namespace HTTrees.Exterior

open ExactCover PowerSeries

variable {V : Type} {K : Type*} [LinearOrder V] [Fintype V] [Field K] [CharZero K]

/-- At the exceptional addition of a protected leaf v, an independent
mask dominating the remaining supported opposite leaf y contains its
support q, hence cannot contain the neighbor p of v. The two sets of
contributing masks, for H and J, are therefore identical. -/
theorem j7_exceptional_outsideCoverFaces {G : SimpleGraph V} {D C : Finset V}
    {v p y q : V} (hv : LeafAt G v p) (hy : LeafAt G y q) (e : G.Adj p q)
    (hyC : y∈C) (hC : C⊆outsideClosed G D v) :
    outsideCoverFaces G (D.erase v) C = outsideCoverFaces G (outsideClosed G D v) C := by
  have HJ : outsideClosed G D v⊆D.erase v := fun z hz =>
    Finset.mem_erase.mpr ⟨(mem_outsideClosed.mp hz).2.1,(mem_outsideClosed.mp hz).1⟩
  ext B
  rw [mem_outsideCoverFaces_of_subset (hC.trans HJ),mem_outsideCoverFaces_of_subset hC]
  constructor
  · rintro ⟨bD,bI,bDom⟩
    obtain ⟨u,hu,hYu⟩ := bDom y hyC
    have hq : q∈B := (hy.2 u hYu) ▸ hu
    refine ⟨?_,bI,bDom⟩
    intro w hw
    obtain ⟨hm,hc⟩ := Finset.mem_sdiff.mp (bD hw)
    obtain ⟨hn,hD⟩ := Finset.mem_erase.mp hm
    refine Finset.mem_sdiff.mpr ⟨mem_outsideClosed.mpr ⟨hD,hn,?_⟩,hc⟩
    intro ha
    have hwp := hv.2 w ha
    subst w
    exact bI hw hq e.ne e
  · rintro ⟨bD,bI,bDom⟩
    exact ⟨fun z hz => Finset.mem_sdiff.mpr
      ⟨HJ (Finset.mem_sdiff.mp (bD hz)).1,(Finset.mem_sdiff.mp (bD hz)).2⟩,bI,bDom⟩

theorem j7_exceptional_homology_eq {G : SimpleGraph V} {D C : Finset V}
    {v p y q : V} (hv : LeafAt G v p) (hy : LeafAt G y q) (e : G.Adj p q)
    (hyC : y∈C) (hC : C⊆outsideClosed G D v) (hI : Independent G C)
    (a : V→K) (ha : ∀ x∉C, a x=0) (han : ∀ x∈C, a x≠0) :
    homologySeries G (D.erase v) a=homologySeries G (outsideClosed G D v) a := by
  rw [independent_support_homologySeries _ C hI a ha (fun x hx=>han x (Finset.mem_inter.mp hx).2),
    independent_support_homologySeries _ C hI a ha (fun x hx=>han x (Finset.mem_inter.mp hx).2),
    outsideCoverSeries,outsideCoverSeries,
    j7_exceptional_outsideCoverFaces hv hy e hyC hC]

#print axioms j7_exceptional_homology_eq

end HTTrees.Exterior
