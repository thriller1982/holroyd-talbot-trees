module

public import HTTrees.AtomicSingleVertexTemplate
public import HTTrees.TreeFirstLargeReduction

@[expose] public section

namespace HTTrees.Exterior

open ExactCover PowerSeries ForestAnalytic
open scoped PowerSeries

variable {n : ℕ}

local notation "Vₙ" => Fin n
local notation "Lₙ" => CovectorField (Fin n)

namespace ExteriorAmbient

noncomputable def forestWhole (G : SimpleGraph Vₙ) (D : Finset Vₙ) : ExteriorAmbient n where
  rational := forestGradedSystem G D
  extended := forestGradedSystem G D
  scalar := fun i => scalarGroundSpan_faceSpan (degreeFaces G D i)
  rationalContract := fun _ => rfl
  extendedContract := fun _ => rfl
  rationalGrade := fun i _ hx => projectDegree_eq_self G D i hx
  extendedGrade := fun i _ hx => projectDegree_eq_self G D i hx

theorem forestWhole_depth {G : SimpleGraph Vₙ} (hG : G.IsAcyclic)
    {D : Finset Vₙ} {d : ℕ} (hm : MinRankOn G D d) :
    (forestWhole G D).HasDepth d := by
  intro b j hj ht
  intro w hw
  obtain ⟨hwD,hwz⟩ := mem_cycleSpace.mp hw
  have H := covector_trdeg_le (F:=covectorGround Vₙ 0) b (Finset.univ : Finset Vₙ)
  have Hn : (Finset.univ : Finset Vₙ).card-d+j <
      (Finset.univ : Finset Vₙ).card-(zeroVertices b Finset.univ).card := by
    exact_mod_cast ht.trans_le H
  have HE := Finset.card_le_card (zeroVertices_mono b (Finset.subset_univ D))
  exact forest_exact_lt_add_zeros hG b D hm (by omega) hwD hwz

theorem forestWhole_normalization (G : SimpleGraph Vₙ) (D : Finset Vₙ) (m : ℕ) :
    (forestWhole G D).normalization m=forestH G D m := by
  let A := forestWhole G D
  change shiftedNormalized (covectorGradedFaces A.extended) m = _
  rw [covectorGradedFaces_normalized A.extended A.extendedContract A.extendedGrade,
    forestH,scaleAt_nat]
  congr 1
  have E : gradedDimensionSeries A.extended=independenceSeries G D (X : ℚ⟦X⟧) := by
    ext k
    rw [gradedDimensionSeries,coeff_mk,← ratSeries_independence,ratSeries,coeff_map,coeff_independenceSeries_X]
    change (Module.finrank Lₙ ↥(degreeSpace G D k) : ℚ) = _
    simp only [Int.coe_castRingHom,Int.cast_natCast]
    exact congrArg (fun x : ℕ => (x : ℚ)) (finrank_degreeSpace (L:=Lₙ) G D k)
  rw [E,independenceSeries,independenceSeries]
  simp only [map_sum,map_pow,substAlgHom_X]

end ExteriorAmbient

theorem vertex_portions_atomic_cross_cut {G : SimpleGraph Vₙ} (hG : G.IsAcyclic)
    {D : Finset Vₙ} {v : Vₙ} (hv : v∈D) {r : ℕ} (hr : 2≤r)
    (hm : MinRankOn G D (2*r)) {F : Finset (Finset Vₙ)}
    (hF : F⊆degreeFaces G D r) (hI : Intersecting F) :
    ∃ s : ℚ, 0≤s ∧ s≤1 ∧
      ((F.filter (v∈ ·)).card : ℚ) ≤
        atomicQuotaMass (forestH G (outsideClosed G D v) ((2*r-1 : ℕ) : ℤ)) (r-1) r s ∧
      ((F.filter (v∉ ·)).card : ℚ) ≤
        atomicQuotaMass (forestH G (D.erase v) ((2*r-1 : ℕ) : ℤ)) r (r-1) (1-s) := by
  classical
  let J := outsideClosed G D v
  let H := D.erase v
  let T := deletedFamily F v
  let U := F.filter (v∉ ·)
  have hT : T⊆degreeFaces G J (r-1) := by
    intro A hA
    obtain ⟨S,hS,rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨hSF,hvS⟩ := Finset.mem_filter.mp hS
    obtain ⟨hsub,hind,hc⟩ := mem_degreeFaces.mp (hF hSF)
    refine mem_degreeFaces.mpr ⟨?_,hind.mono (Finset.erase_subset _ _),by rw [Finset.card_erase_of_mem hvS,hc]⟩
    intro u hu
    obtain ⟨hne,huS⟩ := Finset.mem_erase.mp hu
    exact mem_outsideClosed.mpr ⟨hsub huS,hne,fun h => hind huS hvS hne h.symm⟩
  have hU : U⊆degreeFaces G H r := by
    intro A hA
    obtain ⟨hAF,hvA⟩ := Finset.mem_filter.mp hA
    obtain ⟨hsub,hind,hc⟩ := mem_degreeFaces.mp (hF hAF)
    exact mem_degreeFaces.mpr ⟨fun u hu => Finset.mem_erase.mpr ⟨fun h => hvA (h ▸ hu),hsub hu⟩,hind,hc⟩
  have hTU : WedgeZero (faceSpan (K:=ℚ) T) (faceSpan U) := by
    intro f hf g hg
    apply faceSpan_mul_eq_zero _ hf hg
    intro A hA B hB
    obtain ⟨S,hS,rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨hSF,hvS⟩ := Finset.mem_filter.mp hS
    obtain ⟨hBF,hvB⟩ := Finset.mem_filter.mp hB
    have hu : ∀ s∈F,s.card=r := fun s hs => (mem_degreeFaces.mp (hF hs)).2.2
    obtain ⟨u,huS,huB⟩ := intersecting_meet (by omega) hu hI hSF hBF
    exact Finset.not_disjoint_iff.mpr ⟨u,Finset.mem_erase.mpr ⟨fun h => hvB (h ▸ huB),huS⟩,huB⟩
  have hn : 2*r≤n := by
    obtain ⟨A,hA⟩ := exists_maximalIn G D
    exact (hm A hA).trans (by simpa using Finset.card_le_univ A)
  obtain ⟨s,hs,hL,hR⟩ := (ExteriorAmbient.forestWhole G J).atomic_cross_cut
    (ExteriorAmbient.forestWhole G H) (p:=r-1) (q:=r) (by omega) (by omega) (by omega)
    (ExteriorAmbient.forestWhole_depth hG (by
      have E := hm.outsideClosed hv
      rw [show r-1+r=2*r-1 by omega]
      exact E))
    (ExteriorAmbient.forestWhole_depth hG (by
      have E := hm.erase v
      rw [show r-1+r=2*r-1 by omega]
      exact E))
    (Submodule.span_mono (Set.image_mono hT)) (Submodule.span_mono (Set.image_mono hU)) hTU
  rw [ExteriorAmbient.atomicCutMass,ExteriorAmbient.forestWhole_normalization,
    show r-1+r=2*r-1 by omega] at hL
  rw [ExteriorAmbient.atomicCutMass,ExteriorAmbient.forestWhole_normalization,
    show r+(r-1)=2*r-1 by omega] at hR
  change (Module.finrank ℚ ↥(faceSpan (K:=ℚ) (deletedFamily F v)) : ℚ)≤_ at hL
  rw [← coordinate_map_faceSpan F v,coordinate_rank_faceSpan] at hL
  change (Module.finrank ℚ ↥(faceSpan (K:=ℚ) U) : ℚ)≤_ at hR
  rw [Module.finrank_eq_card_basis (faceSpanBasis (L:=ℚ) U),Fintype.card_coe] at hR
  exact ⟨s,hs.bounds.1,hs.bounds.2,hL,hR⟩

theorem forest_single_large_alt {G : SimpleGraph Vₙ} (hG : G.IsAcyclic)
    {v : Vₙ} {r : ℕ} (hr : 2≤r) (hm : MinRankOn G Finset.univ (2*r))
    {F : Finset (Finset Vₙ)} (hF : F⊆degreeFaces G Finset.univ r) (hI : Intersecting F)
    (hSM : (maxStar G r : ℚ)<F.card)
    (hLarge : forestThreshold G Finset.univ {v} (r-1) <
      (familyContractionRank F (supportCovector {v}) : ℚ)) :
    ∃ d : ℕ, 1≤d ∧ d≤r-1 ∧
      (F.card : ℚ) ≤ singleAltBound
        (forestH G (outsideClosed G Finset.univ v) (2*(r : ℤ)-1))
        (forestH G ((Finset.univ : Finset Vₙ).erase v) (2*(r : ℤ)-1)) (r-1) d := by
  classical
  let D : Finset Vₙ := Finset.univ
  have hv : v∈D := Finset.mem_univ v
  let J := outsideClosed G D v
  let H := D.erase v
  have hCast : ((2*r-1 : ℕ) : ℤ)=2*(r : ℤ)-1 := by omega
  have hA : IsAdmissible G D (2*(r : ℤ)) := by
    intro S hS
    exact (show (2*(r : ℤ)).toNat=2*r by omega).symm ▸ hm S hS
  have hJ : CoeffNN (forestH G J (2*(r : ℤ)-1)) := coeffNN_forestH hG (hA.outsideClosed hv)
  have hH : CoeffNN (forestH G H (2*(r : ℤ)-1)) := coeffNN_forestH hG (hA.erase v)
  obtain ⟨s,hs0,hs1,hL,hR⟩ := vertex_portions_atomic_cross_cut hG hv hr hm hF hI
  rw [hCast] at hL hR
  change _ ≤ atomicQuotaMass (forestH G J (2*(r : ℤ)-1)) _ _ s at hL
  change _ ≤ atomicQuotaMass (forestH G H (2*(r : ℤ)-1)) _ _ (1-s) at hR
  have hhigh : 2/3≤s := by
    by_contra! h
    have M := (atomicQuotaMass_mono hJ (r-1) r) h.le
    have E : atomicQuotaMass (forestH G J (2*(r : ℤ)-1)) (r-1) r (2/3)=
        forestThreshold G D {v} (r-1) := by
      rw [atomicQuotaMass_twoThirds_eq_phi _ (by omega),mul_comm,
        show r-1+r=2*r-1 by omega,← hCast,forest_phi_actual_coeff G J (by omega),
        forestThreshold_singleton hv]
      rfl
    rw [E] at M
    rw [familyContractionRank_singleton,coordinate_rank_faceSpan] at hLarge
    exact (not_lt_of_ge (hL.trans M)) hLarge
  obtain ⟨d,hd,hB⟩ := single_cut_alternating_bound _ _ (r-1)
    (fun i _ => hJ i) (fun i _ => hH i) hhigh hs1
  have hsum : (F.card : ℚ) =
      ((F.filter (v∈ ·)).card : ℚ)+((F.filter (v∉ ·)).card : ℚ) := by
    exact_mod_cast (Finset.card_filter_add_card_filter_not (s:=F) (p:=fun x => v∈x)).symm
  have hBD : (F.card : ℚ) ≤ singleAltBound (forestH G J (2*(r : ℤ)-1))
      (forestH G H (2*(r : ℤ)-1)) (r-1) d := by
    rw [hsum]
    rw [show r-1+1=r by omega] at hB
    exact (add_le_add hL hR).trans hB
  have hdpos : 1≤d := by
    by_contra! h
    have hd0 : d=0 := by omega
    rw [hd0,singleAltBound,quotaWeight,show r-1+(r-1+1)=2*r-1 by omega,← hCast] at hBD
    have Q := forest_phi_actual_coeff G J (k:=r-1) (M:=2*r-1) (by omega) (1 : ℚ⟦X⟧)
    rw [mul_one,map_one,mul_one] at Q
    rw [Q] at hBD
    have L := link_coeff_le_maxStar G D v (r-1)
    rw [show r-1+1=r by omega] at L
    exact (not_lt_of_ge (hBD.trans L)) hSM
  exact ⟨d,hdpos,hd,hBD⟩

theorem forest_single_large_template {G : SimpleGraph Vₙ} (hG : G.IsAcyclic)
    {v : Vₙ} {r : ℕ} (hr : 2≤r) (hm : MinRankOn G Finset.univ (2*r))
    {F : Finset (Finset Vₙ)} (hF : F⊆degreeFaces G Finset.univ r) (hI : Intersecting F)
    (hSM : (maxStar G r : ℚ)<F.card)
    (hLarge : forestThreshold G Finset.univ {v} (r-1) <
      (familyContractionRank F (supportCovector {v}) : ℚ)) :
    ∃ d : ℕ, 1≤d ∧ d≤r-1 ∧
      (maxStar G r : ℚ) < forestTemplateNumerator G Finset.univ v r d := by
  let D : Finset Vₙ := Finset.univ
  have hv : v∈D := Finset.mem_univ v
  have hCast : ((2*r-1 : ℕ) : ℤ)=2*(r : ℤ)-1 := by omega
  have hA : IsAdmissible G D (2*(r : ℤ)) := by
    intro S hS
    exact (show (2*(r : ℤ)).toNat=2*r by omega).symm ▸ hm S hS
  obtain ⟨d,hdpos,hd,hBD⟩ := forest_single_large_alt hG hr hm hF hI hSM hLarge
  have B := singleAltBound_le_template _ _ (r-1) d hd (vertexDifference_coeffNN hG hv hA)
  rw [show 2*(r-1)=2*r-2 by omega,show 2*r-2+1=2*r-1 by omega] at B
  have E := forestTemplateNumerator_decompose (G:=G) hv (by omega : 0<r) d
  rw [vertexMomentL_eq_phi G D v (by omega : 0<r),hCast] at E
  exact ⟨d,hdpos,hd,hSM.trans_le (hBD.trans (B.trans_eq E.symm))⟩

#print axioms vertex_portions_atomic_cross_cut
#print axioms forest_single_large_template

end HTTrees.Exterior
