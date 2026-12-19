module

public import HTTrees.ExteriorSupportDepth
public import HTTrees.ForestRelativeSystem

@[expose] public section

namespace HTTrees.Exterior

open ExactCover Cardinal

universe u

variable {F L V : Type u} [Field F] [Field L] [Algebra F L] [CharZero L] [LinearOrder V]

noncomputable def forestTotalCycles (G : SimpleGraph V) (D : Finset V) (a : V → L) :=
  CycleSpace (contraction a) (forestSpan G D)

noncomputable def forestTotalBoundaries (G : SimpleGraph V) (D : Finset V) (a : V → L) :=
  (forestSpan G D).map (contraction a)

noncomputable abbrev ForestHomologyAmbient (G : SimpleGraph V) (D : Finset V) (a : V → L) :=
  GradedPiece (forestTotalCycles G D a) (forestTotalBoundaries G D a)

noncomputable abbrev forestHomologyMk (G : SimpleGraph V) (D : Finset V) (a : V → L) :
    forestTotalCycles G D a →ₗ[L] ForestHomologyAmbient G D a := (inside _ _).mkQ

theorem contraction_totalCycles_mem (G : SimpleGraph V) (D : Finset V) (a b : V → L)
    {x : E L V} (hx : x∈forestTotalCycles G D a) :
    contraction b x∈forestTotalCycles G D a := by
  obtain ⟨hu,hz⟩ := mem_cycleSpace.mp hx
  have E := DFunLike.congr_fun (contraction_anticomm b a) x
  change contraction a (contraction b x) = -contraction b (contraction a x) at E
  exact mem_cycleSpace.mpr ⟨contraction_mem_forest_span G D b hu,by rw [E,hz,map_zero,neg_zero]⟩

theorem contraction_totalBoundaries_mem (G : SimpleGraph V) (D : Finset V) (a b : V → L)
    {x : E L V} (hx : x∈forestTotalBoundaries G D a) :
    contraction b x∈forestTotalBoundaries G D a := by
  obtain ⟨z,hz,rfl⟩ := Submodule.mem_map.mp hx
  refine ⟨-contraction b z,Submodule.neg_mem _ (contraction_mem_forest_span G D b hz),?_⟩
  rw [map_neg]
  exact (DFunLike.congr_fun (contraction_anticomm a b) z).symm

noncomputable def forestHomologyOperator (G : SimpleGraph V) (D : Finset V) (a b : V → L) :
    ForestHomologyAmbient G D a →ₗ[L] ForestHomologyAmbient G D a :=
  inducedPieceMap (contraction b) (forestTotalCycles G D a) (forestTotalBoundaries G D a)
    (forestTotalCycles G D a) (forestTotalBoundaries G D a)
    (fun _ hx => contraction_totalCycles_mem G D a b hx)
    (fun _ hx => contraction_totalBoundaries_mem G D a b hx)

theorem forestHomologyOperator_mk (G : SimpleGraph V) (D : Finset V) (a b : V → L)
    (x : forestTotalCycles G D a) :
    forestHomologyOperator G D a b (forestHomologyMk G D a x) =
      forestHomologyMk G D a ⟨contraction b x,contraction_totalCycles_mem G D a b x.property⟩ := rfl

noncomputable def forestHomologyOperatorLinear (G : SimpleGraph V) (D : Finset V) (a : V → L) :
    (V → L) →ₗ[L] (ForestHomologyAmbient G D a →ₗ[L] ForestHomologyAmbient G D a) where
  toFun := forestHomologyOperator G D a
  map_add' b c := by
    apply LinearMap.ext
    intro x
    obtain ⟨y,rfl⟩ := (inside (forestTotalCycles G D a) (forestTotalBoundaries G D a)).mkQ_surjective x
    simp only [forestHomologyOperator_mk,LinearMap.add_apply,← map_add]
    apply congrArg (forestHomologyMk G D a)
    apply Subtype.ext
    change contractionLinear (b+c) (y : E L V) = contractionLinear b y + contractionLinear c y
    rw [map_add,LinearMap.add_apply]
  map_smul' c b := by
    apply LinearMap.ext
    intro x
    obtain ⟨y,rfl⟩ := (inside (forestTotalCycles G D a) (forestTotalBoundaries G D a)).mkQ_surjective x
    simp only [forestHomologyOperator_mk,RingHom.id_apply,LinearMap.smul_apply,← map_smul]
    apply congrArg (forestHomologyMk G D a)
    apply Subtype.ext
    change contractionLinear (c • b) (y : E L V) = c • contractionLinear b y
    rw [map_smul,LinearMap.smul_apply]

noncomputable def forestHomologyPiece (G : SimpleGraph V) (D : Finset V) (a : V → L) (i : ℕ) :
    Submodule L (ForestHomologyAmbient G D a) :=
  ((degreeSpace G D i).comap (forestTotalCycles G D a).subtype).map (forestHomologyMk G D a)

noncomputable def forestHomologySystem (G : SimpleGraph V) (D : Finset V) (a : V → L) :
    GradedContractionSystem L V (ForestHomologyAmbient G D a) where
  piece := forestHomologyPiece G D a
  contract := forestHomologyOperatorLinear G D a
  prev b i x hx := by
    obtain ⟨w,hw,rfl⟩ := Submodule.mem_map.mp hx
    refine Submodule.mem_map.mpr ⟨⟨contraction b w,contraction_totalCycles_mem G D a b w.property⟩,
      contraction_mem_degreeSpace G D b i hw,?_⟩
    exact (forestHomologyOperator_mk G D a b w).symm
  zero b x hx := by
    obtain ⟨w,hw,rfl⟩ := Submodule.mem_map.mp hx
    change forestHomologyOperator G D a b _ = 0
    rw [forestHomologyOperator_mk,← map_zero (forestHomologyMk G D a)]
    exact congrArg (forestHomologyMk G D a) (Subtype.ext (contraction_degree_zero G D b hw))
  sq b x := by
    obtain ⟨w,rfl⟩ := (inside (forestTotalCycles G D a) (forestTotalBoundaries G D a)).mkQ_surjective x
    change forestHomologyOperator G D a b (forestHomologyOperator G D a b _) = 0
    rw [forestHomologyOperator_mk,forestHomologyOperator_mk,← map_zero (forestHomologyMk G D a)]
    exact congrArg (forestHomologyMk G D a) (Subtype.ext (contraction_sq_eq_zero b w))
  anti b c x := by
    obtain ⟨w,rfl⟩ := (inside (forestTotalCycles G D a) (forestTotalBoundaries G D a)).mkQ_surjective x
    change forestHomologyOperator G D a b (forestHomologyOperator G D a c _) =
      -forestHomologyOperator G D a c (forestHomologyOperator G D a b _)
    simp only [forestHomologyOperator_mk,← map_neg]
    exact congrArg (forestHomologyMk G D a) (Subtype.ext (DFunLike.congr_fun (contraction_anticomm c b) (w : E L V)))

theorem forestTotalBoundary_in_degree {G : SimpleGraph V} (D : Finset V) (a : V → L) (k : ℕ)
    {x : E L V} (hx : x∈degreeSpace G D k) (hb : x∈forestTotalBoundaries G D a) :
    x∈FirstImage (contraction a) (degreeSpace G D (k+1)) := by
  obtain ⟨z,hz,rfl⟩ := Submodule.mem_map.mp hb
  refine ⟨projectDegree L (k+1) z,projectDegree_mem G D _ hz,?_⟩
  rw [← projectDegree_contraction,projectDegree_eq_self G D k hx]

/-- Exactness on the homology grades follows from the bicomplex calculation
in the ambient exterior algebra. -/
theorem forestHomologySystem_exact_of_quotient {G : SimpleGraph V} (D : Finset V)
    (a b : V → L) (k : ℕ)
    (H : QuotientExactAt (contraction b) (FirstKernel (contraction a) (degreeSpace G D k))
      (FirstKernel (contraction a) (degreeSpace G D (k+1)))
      (FirstImage (contraction a) (degreeSpace G D k))
      (FirstImage (contraction a) (degreeSpace G D (k+1)))) :
    (forestHomologySystem G D a).Exact b k := by
  intro x hx
  obtain ⟨hx,hz⟩ := mem_cycleSpace.mp hx
  obtain ⟨y,hy,rfl⟩ := Submodule.mem_map.mp hx
  change (y : E L V)∈degreeSpace G D k at hy
  change forestHomologyOperator G D a b (forestHomologyMk G D a y)=0 at hz
  rw [forestHomologyOperator_mk] at hz
  have htotal : contraction b y∈forestTotalBoundaries G D a :=
    (Submodule.Quotient.mk_eq_zero (inside (forestTotalCycles G D a) (forestTotalBoundaries G D a))).mp hz
  have hb : contraction b y∈FirstImage (contraction a) (degreeSpace G D k) := by
    cases k with
    | zero =>
      rw [contraction_degree_zero G D b hy]
      exact Submodule.zero_mem _
    | succ k =>
      exact forestTotalBoundary_in_degree D a k (contraction_mem_degreeSpace G D b k hy) htotal
  obtain ⟨z,hz,hzy⟩ := H y (mem_cycleSpace.mpr ⟨hy,(mem_cycleSpace.mp y.property).2⟩) hb
  let z' : forestTotalCycles G D a := ⟨z,mem_cycleSpace.mpr
    ⟨degreeSpace_le_forestSpan G D _ (mem_cycleSpace.mp hz).1,(mem_cycleSpace.mp hz).2⟩⟩
  refine ⟨forestHomologyMk G D a z',Submodule.mem_map.mpr ⟨z',(mem_cycleSpace.mp hz).1,rfl⟩,?_⟩
  change forestHomologyOperator G D a b (forestHomologyMk G D a z')=forestHomologyMk G D a y
  rw [forestHomologyOperator_mk]
  symm
  apply eq_of_sub_eq_zero
  rw [← map_sub]
  exact (Submodule.Quotient.mk_eq_zero _).mpr
    ((Submodule.map_mono (degreeSpace_le_forestSpan G D _)) hzy)

theorem forestHomologySystem_depth_of_independent_support [Fintype V] {G : SimpleGraph V} (hG : G.IsAcyclic)
    {D C A : Finset V} (hDA : D⊆A) {d : ℕ} (hm : MinRankOn G D d)
    (hC : Independent G C) (a : V → L) (ha : ∀ x∉C, a x=0) (hn : ∀ x∈D∩C, a x≠0) :
    (forestHomologySystem G D a).HasDepth F A d := by
  classical
  intro b k hk ht
  let bₒ := covectorOutside C b
  let bᵢ := covectorInside C b
  have Hₒ (x : V) (hx : x∈C) : bₒ x=0 := by simp [bₒ,covectorOutside,hx]
  have Hᵢ (x : V) (hx : x∉C) : bᵢ x=0 := by simp [bᵢ,covectorInside,hx]
  have hB : contraction bₒ+contraction bᵢ=contraction b := by
    rw [← show contraction (bₒ+bᵢ)=contraction bₒ+contraction bᵢ from
      map_add (contractionLinear (K:=L) (V:=V)) bₒ bᵢ,covectorOutside_add_inside]
  have Hzero : zeroVertices (a+bₒ) D ⊆ zeroVertices b A := by
    intro x hx
    obtain ⟨hxD,hx0⟩ := mem_zeroVertices.mp hx
    have hxC : x∉C := by
      intro hxC
      exact hn x (Finset.mem_inter.mpr ⟨hxD,hxC⟩) (by simpa [bₒ,covectorOutside,hxC] using hx0)
    exact mem_zeroVertices.mpr ⟨hDA hxD,by simpa [bₒ,covectorOutside,hxC,ha x hxC] using hx0⟩
  have HZ := Finset.card_le_card Hzero
  have Hn : A.card-d+k < A.card-(zeroVertices b A).card := by
    exact_mod_cast ht.trans_le (covector_trdeg_le (F:=F) b A)
  have HT : ExactAt (contraction a+contraction bₒ) (degreeSpace G D k) (degreeSpace G D (k+1)) := by
    intro x hx
    obtain ⟨hxD,hxc⟩ := mem_cycleSpace.mp hx
    have H := map_add (contractionLinear (K:=L) (V:=V)) a bₒ
    have E : contraction (a+bₒ)=contraction a+contraction bₒ := H
    rw [← E] at hxc ⊢
    exact forest_exact_lt_add_zeros hG (a+bₒ) D hm (by omega) hxD hxc
  apply forestHomologySystem_exact_of_quotient D a b k
  rw [← hB]
  exact exterior_full_quotient_exact_of_total G D C a bₒ bᵢ ha Hₒ Hᵢ k (h:=0)
    (fun i hi B _ _ H => hi (independent_support_homology_degree_zero hC hn H)) HT

#print axioms forestHomologySystem_exact_of_quotient
#print axioms forestHomologySystem_depth_of_independent_support

end HTTrees.Exterior
