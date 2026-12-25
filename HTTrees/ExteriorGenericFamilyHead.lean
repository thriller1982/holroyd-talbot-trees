module

public import HTTrees.ExteriorDiagonalRank
public import HTTrees.ExteriorTransitionFirstLarge
public import HTTrees.GenericContraction
public import HTTrees.GenericForestSeries
public import HTTrees.ExteriorScalarExact
public import HTTrees.ExteriorAtomicNoLarge

@[expose] public section

namespace HTTrees.Exterior

open ExactCover PowerSeries ForestAnalytic
open scoped BigOperators

variable {n : ℕ}

local notation "Vₙ" => Fin n
local notation "Lₙ" => MatrixFunction ℚ (Fin n)

noncomputable def genericFamilyPivots (F : Finset (Finset Vₙ)) : Finset (Finset Vₙ) :=
  pivots (lexWeight Vₙ) ((groundSpan (faceSpan (K:=ℚ) F)).map
    (genericExterior (K:=ℚ)).toLinearMap)

noncomputable def genericShiftedFamily (F : Finset (Finset Vₙ)) : Finset (Finset ℕ) :=
  (genericFamilyPivots F).image (fun A => A.image Fin.val)

theorem genericFamilyPivots_head_le (F : Finset (Finset Vₙ)) (hn : 0 < n) :
    ((genericFamilyPivots F).filter (fun s => (⟨0,hn⟩ : Vₙ)∈s)).card   ≤  
      Module.finrank Lₙ ↥(((groundSpan (faceSpan (K:=ℚ) F)).map
        (genericExterior (K:=ℚ)).toLinearMap).map (coordinate Lₙ ⟨0,hn⟩)) := by
  let v : Vₙ := ⟨0,hn⟩
  let U := (groundSpan (faceSpan (K:=ℚ) F)).map (genericExterior (K:=ℚ)).toLinearMap
  have E : MonomialSupportOn Finset.univ U := fun _ _ _ _ => Finset.subset_univ _
  rw [← card_pivots (lexWeight Vₙ) (U.map (coordinate Lₙ v)) weight_lex_injective]
  apply Finset.card_le_card_of_injOn (fun s : Finset Vₙ => s.erase v)
  · intro s hs
    obtain ⟨hs,hvs⟩ := Finset.mem_filter.mp hs
    apply (lex_pivot_link_iff E (x:=v) (fun x _ => Nat.zero_le _)).2
    exact ⟨Finset.notMem_erase _ _,by rw [Finset.insert_erase hvs]; exact hs⟩
  · intro x hx y hy he
    have H := congrArg (insert v) he
    rwa [Finset.insert_erase (Finset.mem_filter.mp hx).2,
      Finset.insert_erase (Finset.mem_filter.mp hy).2] at H

theorem genericShiftedFamily_head_card (F : Finset (Finset Vₙ)) (hn : 0 < n) :
    ((genericShiftedFamily F).filter (fun s => 0∈s)).card =
      ((genericFamilyPivots F).filter (fun s => (⟨0,hn⟩ : Vₙ)∈s)).card := by
  classical
  have E : ((genericShiftedFamily F).filter (fun s => 0∈s)) =
      (((genericFamilyPivots F).filter (fun s => (⟨0,hn⟩ : Vₙ)∈s)).image
        (fun s => s.image Fin.val)) := by
    ext A
    unfold genericShiftedFamily
    rw [Finset.mem_filter,Finset.mem_image,Finset.mem_image]
    constructor
    · rintro ⟨⟨B,hB,rfl⟩,h₀⟩
      obtain ⟨x,hx,hx0⟩ := Finset.mem_image.mp h₀
      have E : x=(⟨0,hn⟩ : Vₙ) := Fin.ext hx0
      exact ⟨B,Finset.mem_filter.mpr ⟨hB,E ▸ hx⟩,rfl⟩
    · rintro ⟨B,hB,rfl⟩
      obtain ⟨hB,hv⟩ := Finset.mem_filter.mp hB
      exact ⟨⟨B,hB,rfl⟩,Finset.mem_image.mpr ⟨⟨0,hn⟩,hv,rfl⟩⟩
  rw [E,Finset.card_image_of_injective _ (Finset.image_injective Fin.val_injective)]

theorem pullCovector_genericVertex_coordinate (v : Vₙ) :
    pullCovector (fun x : Vₙ => if x=v then (1:Lₙ) else 0) (genericVertex (K:=ℚ)) =
      fun x => matrixEntry ℚ v x := by
  funext x
  rw [pullCovector,genericVertex_single_one,map_sum]
  have E (i : Vₙ) : evalCovector (fun x : Vₙ => if x=v then (1:Lₙ) else 0)
      (matrixEntry ℚ i x • Finsupp.single i 1) = if i=v then matrixEntry ℚ i x else 0 := by
    rw [map_smul,evalCovector_single_one]
    split <;> simp
  simp only [E,Finset.sum_ite_eq',Finset.mem_univ,ite_true]

theorem matrixEntry_ne_zero {K V : Type*} [Field K] [DecidableEq V] (v x : V) :
    matrixEntry K v x≠0 := by
  unfold matrixEntry
  exact fun H => MvPolynomial.X_ne_zero (R:=K) (s:=(v,x))
    ((IsFractionRing.injective _ _) (H.trans (map_zero _).symm))

theorem generic_coordinate_rank_eq_full (F : Finset (Finset Vₙ)) (v : Vₙ) :
    Module.finrank Lₙ ↥(((groundSpan (faceSpan (K:=ℚ) F)).map
      (genericExterior (K:=ℚ)).toLinearMap).map (coordinate Lₙ v)) =
        familyContractionRank F (supportCovector (L:=ℚ) Finset.univ) := by
  classical
  let U := faceSpan (K:=ℚ) F
  let U' := faceSpan (K:=Lₙ) F
  let g := (genericExterior (K:=ℚ) (V:=Vₙ)).toLinearMap
  let b := fun x => matrixEntry ℚ v x
  let a := fun _ : Vₙ => (1:Lₙ)
  let a₀ := fun _ : Vₙ => (1:ℚ)
  have E : (coordinate Lₙ v).comp g=g.comp (contraction b) := by
    apply LinearMap.ext
    intro x
    change contraction (fun x : Vₙ => if x=v then 1 else 0)
      (ExteriorAlgebra.map (genericVertex (K:=ℚ)) x) =
        ExteriorAlgebra.map (genericVertex (K:=ℚ)) (contraction b x)
    rw [contraction_map,pullCovector_genericVertex_coordinate]
  change Module.finrank Lₙ ↥(((groundSpan U).map g).map (coordinate Lₙ v))=_
  rw [← Submodule.map_comp,E,Submodule.map_comp,groundSpan_faceSpan]
  have hg : Function.Injective g := genericExterior_injective (K:=ℚ)
  have HE : Module.finrank Lₙ ↥((U'.map (contraction b)).map g) =
      Module.finrank Lₙ ↥(U'.map (contraction b)) := by
    rw [← LinearMap.range_domRestrict]
    exact (LinearEquiv.ofInjective (g.domRestrict (U'.map (contraction b)))
      (hg.comp Subtype.val_injective)).finrank_eq.symm
  rw [HE,contraction_rank_same_support F b a (fun x => by
    simp [b,a,matrixEntry_ne_zero])]
  have HU : (scalarGroundSpan (Q:=Lₙ) U).map (contraction a) =
      scalarGroundSpan (U.map (contraction a₀)) := by
    apply scalarGroundSpan_map
    intro x
    have H := contraction_scalarEmbed (Q:=Lₙ) a₀ x
    simpa [a,a₀] using H
  have HS : scalarGroundSpan (Q:=Lₙ) U=U' := scalarGroundSpan_faceSpan F
  change Module.finrank Lₙ ↥(U'.map (contraction a))=_
  rw [← HS,HU,finrank_scalarGroundSpan,familyContractionRank]
  have HA : supportCovector (L:=ℚ) (Finset.univ : Finset Vₙ)=a₀ := by
    funext x
    simp [supportCovector,a₀]
  rw [HA]

theorem genericShiftedFamily_head_le (F : Finset (Finset Vₙ)) (hn : 0 < n) :
    ((genericShiftedFamily F).filter (fun s => 0∈s)).card   ≤  
      familyContractionRank F (supportCovector (L:=ℚ) Finset.univ) := by
  rw [genericShiftedFamily_head_card F hn,← generic_coordinate_rank_eq_full F ⟨0,hn⟩]
  exact genericFamilyPivots_head_le F hn

theorem genericShiftedFamily_card (F : Finset (Finset Vₙ)) :
    (genericShiftedFamily F).card=F.card := by
  rw [genericShiftedFamily,Finset.card_image_of_injective _ (Finset.image_injective Fin.val_injective),
    genericFamilyPivots,generic_pivot_dimension,Module.finrank_eq_card_basis (faceSpanBasis (L:=ℚ) F),
    Fintype.card_coe]

theorem genericShiftedFamily_shifted (F : Finset (Finset Vₙ)) :
    ShiftedFaces (genericShiftedFamily F) := by
  classical
  intro t ht x y hy htY hx
  obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp ht
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp htY
  let i : Fin n := ⟨x,hy.trans j.isLt⟩
  have hi : i∉s := fun h => hx (Finset.mem_image.mpr ⟨i,h,rfl⟩)
  have HI := generic_lexPivots_shifted (faceSpan (K:=ℚ) F) s hs (show i<j from hy) hj hi
  refine Finset.mem_image.mpr ⟨insert i (s.erase j),HI,?_⟩
  rw [Finset.image_insert,Finset.image_erase Fin.val_injective]

theorem genericShiftedFamily_subset {G : SimpleGraph Vₙ} {D : Finset Vₙ} {F : Finset (Finset Vₙ)}
    (hF : F⊆independentFaces G D) :
    genericShiftedFamily F⊆genericForestFaceFamily G D := by
  apply Finset.image_mono
  apply pivots_mono
  apply Submodule.map_mono
  change groundSpan (faceSpan (K:=ℚ) F) ≤ groundSpan (faceSpan (K:=ℚ) (independentFaces G D))
  rw [groundSpan_faceSpan,groundSpan_faceSpan]
  exact Submodule.span_mono (Set.image_mono hF)

theorem genericShiftedFamily_intersecting {F : Finset (Finset Vₙ)}
    (hI : Intersecting F) (hn : ∀ s∈F,s.Nonempty) :
    Intersecting (genericShiftedFamily F) := by
  classical
  have H (s : Finset Vₙ) (hs : s∈F) (t : Finset Vₙ) (ht : t∈F) : ¬Disjoint s t := by
    intro hd
    by_cases E : s=t
    · obtain ⟨x,hx⟩ := hn s hs
      exact Finset.disjoint_left.mp hd hx (E ▸ hx)
    · obtain ⟨x,hx,ht⟩ := hI s hs t ht E
      exact Finset.disjoint_left.mp hd hx ht
  intro A hA B hB _
  obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hA
  obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hB
  have h := generic_pivots_cross (K:=ℚ) (U:=faceSpan F) (W:=faceSpan F) (fun _ hx _ hy =>
    faceSpan_mul_eq_zero H hx hy) hs ht
  obtain ⟨x,hx,hy⟩ := Finset.not_disjoint_iff.mp h
  exact ⟨x.val,Finset.mem_image_of_mem _ hx,Finset.mem_image_of_mem _ hy⟩

theorem genericShiftedFamily_uniform {F : Finset (Finset Vₙ)} {r : ℕ}
    (hF : ∀ s∈F,s.card=r) {s : Finset ℕ} (hs : s∈genericShiftedFamily F) : s.card=r := by
  obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hs
  rw [Finset.card_image_of_injective _ Fin.val_injective]
  obtain ⟨w,hw,hw'⟩ := mem_pivots.mp ht
  obtain ⟨x,hx,rfl⟩ := Submodule.mem_map.mp hw
  rw [groundSpan_faceSpan] at hx
  have HE (u : E Lₙ Vₙ) (hu : u∈faceSpan F) : projectDegree Lₙ r u=u := by
    induction hu using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨A,hA,rfl⟩ := hy
      rw [projectDegree_basis,ite_eq_left (hF A hA)]
    | zero => rw [map_zero]
    | add x y _ _ hx hy => rw [map_add,hx,hy]
    | smul a x _ hx => rw [map_smul,hx]
  have HG : projectDegree Lₙ r (genericExterior (K:=ℚ) x)=genericExterior (K:=ℚ) x := by
    let M : Matrix Vₙ Vₙ Lₙ := fun i j => matrixEntry ℚ i j
    change projectDegree Lₙ r (matrixExterior M x)=matrixExterior M x
    rw [projectDegree_matrixExterior,HE x hx]
  have HT := congrArg (fun z => faceCoeff z t) HG
  rw [faceCoeff_projectDegree] at HT
  by_contra h
  rw [ite_eq_right h] at HT
  exact hw'.1 HT.symm

theorem forest_no_large_generic {G : SimpleGraph Vₙ} {r : ℕ} {F : Finset (Finset Vₙ)}
    (hr : 3 ≤ r) (hG : G.IsAcyclic) (hm : MinRankOn G Finset.univ (2*r)) (hn : 4*r ≤ n)
    (hF : UniformIndependent G r F) (hI : Intersecting F) {e : ℚ}
    (hNo : (familyContractionRank F (supportCovector (L:=ℚ) Finset.univ) : ℚ) ≤ 
      forestThreshold G Finset.univ Finset.univ (r-1)+e) :
    (F.card : ℚ) ≤ momentL G Finset.univ r momentF+e := by
  let P := genericForestFaceFamily G Finset.univ
  let A := genericShiftedFamily F
  have hSub : A⊆P := genericShiftedFamily_subset
    (fun s hs => mem_independentFaces.mpr ⟨Finset.subset_univ _,(hF s hs).2⟩)
  have hNon (s : Finset Vₙ) (hs : s∈F) : s.Nonempty := Finset.card_pos.mp (by rw [(hF s hs).1]; omega)
  have hhead := genericShiftedFamily_head_le F (show 0 < n by omega)
  have hhead' : ((A.filter (0∈·)).card : ℚ) ≤ 
      (familyContractionRank F (supportCovector (L:=ℚ) Finset.univ) : ℚ) := by exact_mod_cast hhead
  rw [forestThreshold_full_support hG _ hm (by omega),show r-1+1=r by omega] at hNo
  rw [← genericShiftedFamily_card F]
  have hAdm : IsAdmissible G Finset.univ (2*r) := by
    change MinRankOn G Finset.univ ((2*(r:ℤ)).toNat)
    rwa [show (2*(r:ℤ)).toNat=2*r by omega]
  exact forest_no_large_from_shifted hG Finset.univ hr hAdm
    (by simpa using hn) (genericForestFaceFamily_downward _ _) (genericForestFaceFamily_shifted _ _)
    (genericForestFaceFamily_extend hG _ hm) (genericForestFaceFamily_rank_card _ _) hSub
    (genericShiftedFamily_shifted F) (genericShiftedFamily_intersecting hI hNon)
    (fun _ hs => genericShiftedFamily_uniform (fun s hs => (hF s hs).1) hs) (hhead'.trans hNo)

#print axioms genericShiftedFamily_head_le
#print axioms forest_no_large_generic

end HTTrees.Exterior
