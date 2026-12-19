module

public import HTTrees.GenericMatrixCovectorBridge
public import HTTrees.MatrixDegreeTransport
public import HTTrees.ContractionImageChain
public import HTTrees.ExteriorPivotFacet

@[expose] public section

namespace HTTrees.Exterior

open ExactCover

variable {n : ℕ}

local notation "VN" => Fin n
local notation "CL" => CovectorField VN
local notation "EM" => E CL VN
local notation "CSystem" => GradedContractionSystem CL VN EM

noncomputable def covectorImageTotal (C : CSystem) (i : ℕ) : Submodule CL EM :=
  ⨆ k : ℕ, (C.genericImages i k).map (matrixExterior (covectorMatrix n)).toLinearMap

theorem genericImages_le_piece (C : CSystem) (i k : ℕ) :
    C.genericImages i k≤C.piece k := by
  induction i generalizing k with
  | zero => exact le_rfl
  | succ i ih =>
    rintro x ⟨y,hy,rfl⟩
    exact C.prev _ k y (ih (k+1) hy)

theorem covectorImageTotal_succ (C : CSystem) (hcontr : ∀ a, C.contract a=contraction a)
    {i : ℕ} (hi : i<n) :
    covectorImageTotal C (i+1)=(covectorImageTotal C i).map (coordinate CL ⟨i,hi⟩) := by
  rw [covectorImageTotal,covectorImageTotal,Submodule.map_iSup]
  have E (k : ℕ) :
      (((C.genericImages i k).map (matrixExterior (covectorMatrix n)).toLinearMap).map (coordinate CL ⟨i,hi⟩)) =
        ((C.genericImages i k).map (C.contract (fun v => covectorVariable (i,v)))).map
          (matrixExterior (covectorMatrix n)).toLinearMap := by
    rw [matrixExterior_map_contraction,hcontr]
    rfl
  apply le_antisymm
  · apply iSup_le
    intro k
    apply le_trans (Eq.le (E (k+1)).symm)
    exact (le_iSup (fun k => (((C.genericImages i k).map (matrixExterior (covectorMatrix n)).toLinearMap).map
      (coordinate CL ⟨i,hi⟩))) (k+1))
  · apply iSup_le
    intro k
    rw [E]
    cases k with
    | zero =>
      rintro x ⟨_,⟨y,hy,rfl⟩,rfl⟩
      rw [C.zero _ y (genericImages_le_piece C i 0 hy),map_zero]
      exact Submodule.zero_mem _
    | succ k =>
      exact le_iSup (fun k => (C.genericImages (i+1) k).map (matrixExterior (covectorMatrix n)).toLinearMap) k

theorem covectorImageTotal_support (C : CSystem) (hcontr : ∀ a, C.contract a=contraction a)
    (i : ℕ) (hi : i≤n) :
    MonomialSupportOn ((finHead n i)ᶜ) (covectorImageTotal C i) := by
  have H (i : ℕ) (hi : i≤n) (x : VN) (hx : x.val < i) :
      ∀ w∈covectorImageTotal C i, coordinate CL x w=0 := by
    induction i with
    | zero => omega
    | succ i ih =>
      have hin : i<n := by omega
      rw [covectorImageTotal_succ C hcontr hin]
      rintro w ⟨z,hz,rfl⟩
      by_cases h : x.val=i
      · have E : x=⟨i,hin⟩ := Fin.ext h
        rw [E]
        exact contraction_sq_eq_zero _ _
      · change coordinate CL x (contraction (fun y : VN => if y=⟨i,hin⟩ then 1 else 0) z)=0
        rw [coordinate_anticomm_contraction,ih (by omega) (by omega) z hz,map_zero,neg_zero]
  intro w hw s hn x hx
  rw [Finset.mem_compl,mem_finHead]
  intro h
  exact hn (no_faces_of_coordinate_zero (H i hi x h w hw) hx)

theorem covectorImageGrade (C : CSystem) (hcontr : ∀ a, C.contract a=contraction a)
    (hgrade : ∀ k x, x∈C.piece k → projectDegree CL k x=x)
    (i k : ℕ) (x : EM) (hx : x∈C.genericImages i k) :
    projectDegree CL k x=x := by
  induction i generalizing k x with
  | zero => exact hgrade k x hx
  | succ i ih =>
    obtain ⟨y,hy,rfl⟩ := Submodule.mem_map.mp hx
    rw [hcontr,projectDegree_contraction,ih (k+1) y hy]

theorem covectorImageTotal_projectDegree (C : CSystem) (hcontr : ∀ a, C.contract a=contraction a)
    (hgrade : ∀ k x, x∈C.piece k → projectDegree CL k x=x)
    (i k : ℕ) :
    (covectorImageTotal C i).map (projectDegree CL k) ≤
      (C.genericImages i k).map (matrixExterior (covectorMatrix n)).toLinearMap := by
  rw [covectorImageTotal,Submodule.map_iSup]
  apply iSup_le
  intro j
  rintro w ⟨_,⟨x,hx,rfl⟩,rfl⟩
  change projectDegree CL k (matrixExterior (covectorMatrix n) x)∈_
  rw [projectDegree_matrixExterior]
  by_cases hj : j=k
  · subst j
    rw [covectorImageGrade C hcontr hgrade i k x hx]
    exact Submodule.mem_map.mpr ⟨x,hx,rfl⟩
  · have H0 : projectDegree CL k x=0 := by
      apply (faceBasis (K:=CL) (V:=VN)).repr.injective
      ext s
      change faceCoeff (projectDegree CL k x) s=faceCoeff 0 s
      rw [← covectorImageGrade C hcontr hgrade i j x hx,faceCoeff_projectDegree,faceCoeff_projectDegree]
      by_cases hks : s.card=k
      · have hjs : s.card≠j := fun e => hj (e.symm.trans hks)
        simp [hks,Ne.symm hj,faceCoeff]
      · simp [hks,faceCoeff]
    rw [H0,map_zero]
    exact Submodule.zero_mem _

/-- Generic-depth face extension on the actual covector-field matrix.
This is the depth-to-shifted-facet bridge, independent of how the
starting graded contraction system acquires its depth. -/
theorem covector_depth_pivot_extend (C : CSystem) (hcontr : ∀ a, C.contract a=contraction a)
    (hgrade : ∀ k x, x∈C.piece k → projectDegree CL k x=x)
    {d : ℕ} (hd : d≤n) (hdepth : C.HasDepth (covectorGround VN 0) Finset.univ d)
    {s : Finset VN} (hs : s∈pivots (lexWeight VN) (covectorImageTotal C 0)) (hr : s.card<d) :
    ∃ x∉s, insert x s∈pivots (lexWeight VN) (covectorImageTotal C 0) := by
  letI : Module.Finite CL EM := Module.Finite.of_basis faceBasis
  have hdn : d≤(Finset.univ : Finset VN).card := by simpa using hd
  refine exterior_pivot_extend_from_exact_prefix hd (covectorImageTotal C)
    (covectorImageTotal_support C hcontr) (fun _ hi => covectorImageTotal_succ C hcontr hi)
    ?_ ?_ hs hr
  · intro i k w hw
    have H := covectorImageTotal_projectDegree C hcontr hgrade i k
      (Submodule.mem_map.mpr ⟨w,hw,rfl⟩)
    exact le_iSup (fun k => (C.genericImages i k).map (matrixExterior (covectorMatrix n)).toLinearMap) k H
  · intro i hi k hk w hw hwk hzero
    have H := covectorImageTotal_projectDegree C hcontr hgrade i k
      (Submodule.mem_map.mpr ⟨w,hw,hwk⟩)
    obtain ⟨x,hx,rfl⟩ := Submodule.mem_map.mp H
    change coordinate CL ⟨i,hi⟩ (matrixExterior (covectorMatrix n) x)=0 at hzero
    rw [coordinate_matrixExterior,← map_zero (matrixExterior (covectorMatrix n))] at hzero
    have hz := matrixExterior_injective_of_det_ne_zero (covectorMatrix n) covectorMatrix_det_ne_zero hzero
    change contraction (fun v => covectorVariable (i,v)) x=0 at hz
    rw [C.genericImages_eq_kernels Finset.univ hdn hdepth i k (by omega)] at hx
    have E := C.genericKernels_contract i
    have hz' : (C.genericKernels i).contract (fun v => covectorVariable (i,v)) x=0 := by rw [E,hcontr]; exact hz
    have HE := C.genericKernels_exact Finset.univ hdn hdepth i k (by omega)
    obtain ⟨y,hy,hyx⟩ := HE x (mem_cycleSpace.mpr ⟨hx,hz'⟩)
    rw [← C.genericImages_eq_kernels Finset.univ hdn hdepth i (k+1) (by omega)] at hy
    rw [E] at hyx
    have hx' : x∈C.genericImages (i+1) k := Submodule.mem_map.mpr ⟨y,hy,hyx⟩
    exact le_iSup (fun k => (C.genericImages (i+1) k).map (matrixExterior (covectorMatrix n)).toLinearMap) k
      (Submodule.mem_map.mpr ⟨x,hx',rfl⟩)

#print axioms covector_depth_pivot_extend

end HTTrees.Exterior
