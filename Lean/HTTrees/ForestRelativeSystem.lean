module

public import HTTrees.GradedContractionSystem
public import HTTrees.ForestRelativeComplex

@[expose] public section

noncomputable section

namespace HTTrees.Exterior

open Cardinal ExactCover

universe u

variable {F L V : Type u} [Field F] [Field L] [Algebra F L]
  [LinearOrder V] [CharZero L]

abbrev ForestRelativeAmbient (G : SimpleGraph V) (J D : Finset V) :=
  GradedPiece (forestSpan (L := L) G D) (forestSpan (L := L) G J)

abbrev relForestMk (G : SimpleGraph V) (J D : Finset V) :
    forestSpan (L := L) G D →ₗ[L] ForestRelativeAmbient (L := L) G J D :=
  (inside _ _).mkQ

def forestRelativeOperator (G : SimpleGraph V) (J D : Finset V) (a : V → L) :
    ForestRelativeAmbient (L := L) G J D →ₗ[L] ForestRelativeAmbient (L := L) G J D :=
  inducedPieceMap (contraction a) (forestSpan G D) (forestSpan G J)
    (forestSpan G D) (forestSpan G J)
    (fun _ hx => contraction_mem_forest_span G D a hx)
    (fun _ hx => contraction_mem_forest_span G J a hx)

omit [CharZero L] in
theorem forestRelativeOperator_mk (G : SimpleGraph V) (J D : Finset V) (a : V → L)
    (x : forestSpan (L := L) G D) :
    forestRelativeOperator G J D a (relForestMk G J D x) =
      relForestMk G J D ⟨contraction a x,contraction_mem_forest_span G D a x.property⟩ := rfl

def forestRelativeOperatorLinear (G : SimpleGraph V) (J D : Finset V) :
    (V → L) →ₗ[L] (ForestRelativeAmbient (L := L) G J D →ₗ[L]
      ForestRelativeAmbient (L := L) G J D) where
  toFun := forestRelativeOperator G J D
  map_add' a b := by
    apply LinearMap.ext
    intro x
    obtain ⟨y,rfl⟩ := (inside (forestSpan (L := L) G D) (forestSpan G J)).mkQ_surjective x
    simp only [forestRelativeOperator_mk,LinearMap.add_apply,← map_add]
    apply congrArg (relForestMk G J D)
    apply Subtype.ext
    change contractionLinear (a+b) (y : E L V) = contractionLinear a y + contractionLinear b y
    rw [map_add,LinearMap.add_apply]
  map_smul' c a := by
    apply LinearMap.ext
    intro x
    obtain ⟨y,rfl⟩ := (inside (forestSpan (L := L) G D) (forestSpan G J)).mkQ_surjective x
    simp only [forestRelativeOperator_mk,RingHom.id_apply,LinearMap.smul_apply,← map_smul]
    apply congrArg (relForestMk G J D)
    apply Subtype.ext
    change contractionLinear (c • a) (y : E L V) = c • contractionLinear a y
    rw [map_smul,LinearMap.smul_apply]

def forestRelativeDegree (G : SimpleGraph V) (J D : Finset V) (i : ℕ) :
    Submodule L (ForestRelativeAmbient (L := L) G J D) :=
  ((degreeSpace G D i).comap (forestSpan G D).subtype).map (relForestMk G J D)

theorem mem_forestRelativeDegree (G : SimpleGraph V) (J D : Finset V) (i : ℕ)
    (x : ForestRelativeAmbient (L := L) G J D) :
    x ∈ forestRelativeDegree G J D i ↔
      ∃ w : forestSpan (L := L) G D, (w : E L V) ∈ degreeSpace G D i ∧
        relForestMk G J D w = x := Submodule.mem_map

noncomputable def forestRelativeSystem (G : SimpleGraph V) (J D : Finset V) :
    GradedContractionSystem L V (ForestRelativeAmbient (L := L) G J D) where
  piece := forestRelativeDegree G J D
  contract := forestRelativeOperatorLinear G J D
  prev a i x hx := by
    obtain ⟨w,hw,rfl⟩ := (mem_forestRelativeDegree G J D (i+1) x).mp hx
    refine Submodule.mem_map.mpr ⟨⟨contraction a w,contraction_mem_forest_span G D a w.property⟩,
      contraction_mem_degreeSpace G D a i hw,?_⟩
    exact (forestRelativeOperator_mk G J D a w).symm
  zero a x hx := by
    obtain ⟨w,hw,rfl⟩ := (mem_forestRelativeDegree G J D 0 x).mp hx
    change forestRelativeOperator G J D a _ = 0
    rw [forestRelativeOperator_mk,← map_zero (relForestMk G J D)]
    exact congrArg (relForestMk G J D) (Subtype.ext (contraction_degree_zero G D a hw))
  sq a x := by
    obtain ⟨w,rfl⟩ := (inside (forestSpan (L := L) G D) (forestSpan G J)).mkQ_surjective x
    change forestRelativeOperator G J D a (forestRelativeOperator G J D a _) = 0
    rw [forestRelativeOperator_mk,forestRelativeOperator_mk,← map_zero (relForestMk G J D)]
    exact congrArg (relForestMk G J D) (Subtype.ext (contraction_sq_eq_zero a w))
  anti a b x := by
    obtain ⟨w,rfl⟩ := (inside (forestSpan (L := L) G D) (forestSpan G J)).mkQ_surjective x
    change forestRelativeOperator G J D a (forestRelativeOperator G J D b _) =
      -forestRelativeOperator G J D b (forestRelativeOperator G J D a _)
    simp only [forestRelativeOperator_mk,← map_neg]
    exact congrArg (relForestMk G J D) (Subtype.ext (DFunLike.congr_fun (contraction_anticomm b a) (w : E L V)))

theorem forestRelativeSystem_exact {G : SimpleGraph V} (hG : G.IsAcyclic)
    (a : V → L) {J D A : Finset V} (hJD : J ⊆ D) (hDA : D ⊆ A) {m j : ℕ}
    (hJ : MinRankOn G J m) (hD : MinRankOn G D m)
    (htr : ((A.card-m+j : ℕ) : Cardinal) <
        Algebra.trdeg F (IntermediateField.adjoin F (a '' (A : Set V)))) :
    (forestRelativeSystem G J D).Exact a j := by
  intro x hx'
  obtain ⟨hx,hzero⟩ := mem_cycleSpace.mp hx'
  obtain ⟨w,hw,rfl⟩ := (mem_forestRelativeDegree G J D j x).mp hx
  change forestRelativeOperator G J D a _ = 0 at hzero
  rw [forestRelativeOperator_mk] at hzero
  have hmem : contraction a w ∈ forestSpan G J := (Submodule.Quotient.mk_eq_zero (inside (forestSpan G D) (forestSpan G J))).mp hzero
  have hwb : contraction a w ∈ degreeSpace G J (j-1) := by
    have H := projectDegree_mem G J (j-1) hmem
    have K : contraction a w ∈ degreeSpace G D (j-1) := by
      cases j with
      | zero => rw [contraction_degree_zero G D a hw]; exact Submodule.zero_mem _
      | succ k => simpa using contraction_mem_degreeSpace G D a k hw
    rwa [projectDegree_eq_self G D _ K] at H
  obtain ⟨z,hz,hzy⟩ := forest_relative_exact_of_ambient_trdeg hG a hJD hDA hJ hD htr hw hwb
  let z' : forestSpan (L := L) G D := ⟨z,degreeSpace_le_forestSpan G D _ hz⟩
  refine ⟨relForestMk G J D z',Submodule.mem_map.mpr ⟨z',hz,rfl⟩,?_⟩
  change forestRelativeOperator G J D a _ = relForestMk G J D w
  rw [forestRelativeOperator_mk]
  symm
  apply eq_of_sub_eq_zero
  rw [← map_sub]
  exact (Submodule.Quotient.mk_eq_zero _).mpr (degreeSpace_le_forestSpan G J _ hzy)

noncomputable instance forestRelativeAmbient_finite (G : SimpleGraph V) (J D : Finset V) :
    Module.Finite L (ForestRelativeAmbient (L:=L) G J D) := by
  letI : Module.Finite L (forestSpan (L:=L) G D) :=
    Module.Finite.of_basis (faceSpanBasis (independentFaces G D))
  infer_instance

/-- The j-th piece of the total relative module has the difference
of the two ordinary face dimensions. -/
theorem forestRelativeDegree_rank (G : SimpleGraph V) {J D : Finset V} (hJD : J ⊆ D) (j : ℕ) :
    Module.finrank L (forestRelativeDegree (L:=L) G J D j) +
      (degreeFaces G J j).card = (degreeFaces G D j).card := by
  let S : Submodule L (E L V) := degreeSpace G D j
  let T : Submodule L (E L V) := degreeSpace G J j
  let f : S →ₗ[L] ForestRelativeAmbient (L:=L) G J D :=
    (relForestMk G J D).comp (Submodule.inclusion (degreeSpace_le_forestSpan G D j))
  have hr : f.range = forestRelativeDegree G J D j := by
    ext x
    constructor
    · rintro ⟨y,rfl⟩
      exact Submodule.mem_map.mpr ⟨⟨y,degreeSpace_le_forestSpan G D j y.property⟩,y.property,rfl⟩
    · rintro ⟨w,hw,rfl⟩
      exact LinearMap.mem_range.mpr ⟨⟨w,hw⟩,rfl⟩
  have hk : f.ker = T.comap S.subtype := by
    ext x
    change Submodule.Quotient.mk (p := inside (forestSpan (L:=L) G D) (forestSpan G J))
      (Submodule.inclusion (degreeSpace_le_forestSpan G D j : S ≤ forestSpan G D) x) = 0 ↔
      (x : E L V) ∈ T
    rw [Submodule.Quotient.mk_eq_zero (inside (forestSpan G D) (forestSpan G J))]
    change (x : E L V) ∈ forestSpan G J ↔ (x : E L V) ∈ T
    refine ⟨fun h => ?_,fun h => (degreeSpace_le_forestSpan G J j : T ≤ forestSpan G J) h⟩
    have H := projectDegree_mem G J j h
    rwa [projectDegree_eq_self G D j (show (x : E L V) ∈ degreeSpace G D j from x.property)] at H
  have H := f.finrank_range_add_finrank_ker
  rw [hr,hk,(Submodule.comapSubtypeEquivOfLe (p:=T) (q:=S)
    (degreeSpace_mono G hJD j)).finrank_eq] at H
  change Module.finrank L _ + Module.finrank L (degreeSpace G J j) =
    Module.finrank L (degreeSpace G D j) at H
  simpa only [finrank_degreeSpace] using H

#print axioms forestRelativeSystem_exact
#print axioms forestRelativeDegree_rank

end HTTrees.Exterior
