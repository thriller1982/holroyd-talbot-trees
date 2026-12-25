module

public import HTTrees.ExteriorMask
public import HTTrees.ContractionSumDepth
public import HTTrees.GenericOrderedSupport

@[expose] public section

namespace HTTrees.Exterior

open ExactCover

variable {L V : Type*} [Field L] [CharZero L] [LinearOrder V]

theorem supported_mask_mem_degree {G : SimpleGraph V} {D J : Finset V} {j : ℕ} {u : E L V}
    (hu : u∈degreeSpace G D j) : maskProjection J ∅ u∈degreeSpace G J j := by
  induction hu using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨s,hs,rfl⟩ := hw
    rw [maskProjection_basis]
    split
    · obtain ⟨_,hi,hk⟩ := mem_degreeFaces.mp hs
      exact basis_mem_faceSpan (mem_degreeFaces.mpr
        ⟨Finset.sdiff_eq_empty_iff_subset.mp (by assumption),hi,hk⟩)
    · exact Submodule.zero_mem _
  | zero => simp
  | add x y _ _ hx hy => exact map_add (maskProjection J ∅) x y ▸ Submodule.add_mem _ hx hy
  | smul c x _ hx => exact map_smul (maskProjection J ∅) c x ▸ Submodule.smul_mem _ c hx

theorem supported_mask_eq_self {G : SimpleGraph V} {J : Finset V} {j : ℕ} {u : E L V}
    (hu : u∈degreeSpace G J j) : maskProjection J ∅ u=u := by
  induction hu using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨s,hs,rfl⟩ := hw
    rw [maskProjection_basis,if_pos (Finset.sdiff_eq_empty_iff_subset.mpr (mem_degreeFaces.mp hs).1)]
  | zero => simp
  | add x y _ _ hx hy => simp only [map_add,hx,hy]
  | smul c x _ hx => simp only [map_smul,hx]

/-- Restricting to a domain which contains the support preserves the
boundary status of any vector already in that domain. -/
theorem exterior_image_inf_kernel_of_support (G : SimpleGraph V) {D J : Finset V} (hJD : J⊆D)
    (a : V → L) (ha : ∀ x∉J, a x=0) (k : ℕ) :
    FirstImage (contraction a) (degreeSpace G D (k+1)) ⊓ FirstKernel (contraction a) (degreeSpace G J k)
      = FirstImage (contraction a) (degreeSpace G J (k+1)) := by
  ext x
  constructor
  · intro hx
    obtain ⟨⟨z,hz,hzc⟩,hxK⟩ := Submodule.mem_inf.mp hx
    have H := (mem_cycleSpace.mp hxK).1
    refine ⟨maskProjection J ∅ z,supported_mask_mem_degree hz,?_⟩
    rw [← maskProjection_contraction a J ∅ ha,hzc,supported_mask_eq_self H]
  · rintro ⟨z,hz,rfl⟩
    exact ⟨⟨z,degreeSpace_mono G hJD _ hz,rfl⟩,
      mem_cycleSpace.mpr ⟨contraction_mem_degreeSpace G J a k hz,contraction_sq_eq_zero _ _⟩⟩

section ActualSum

variable {n : ℕ}

local notation "Vₙ" => Fin n
local notation "Lₙ" => CovectorField (Fin n)
local notation "Fₙ" => covectorGround (Fin n) 0

noncomputable def covectorForestAmbientSum (G : SimpleGraph Vₙ) (D J : Finset Vₙ) (a : Vₙ → ℚ) :
    GradedContractionSystem Lₙ Vₙ (E Lₙ Vₙ) :=
  (covectorForestImage G D a).sup (covectorForestKernel G J a) rfl

theorem covector_forestAmbientSum_depth {G : SimpleGraph Vₙ} {D J : Finset Vₙ} (hJD : J⊆D)
    {a : Vₙ → ℚ} (ha : ∀ x∉J, a x=0) {d : ℕ} (hd : d≤n)
    (hD : (covectorForestImage G D a).HasDepth Fₙ Finset.univ d)
    (hJ : (covectorForestKernel G J a).HasDepth Fₙ Finset.univ d)
    (hJD' : (covectorForestImage G J a).HasDepth Fₙ Finset.univ (d-1)) :
    (covectorForestAmbientSum G D J a).HasDepth Fₙ Finset.univ d := by
  have E (k : ℕ) : (covectorForestImage G J a).piece k =
      (covectorForestImage G D a).piece k ⊓ (covectorForestKernel G J a).piece k :=
    (exterior_image_inf_kernel_of_support G hJD (fun x => algebraMap ℚ Lₙ (a x))
      (fun x hx => by simp [ha x hx]) k).symm
  have H := GradedContractionSystem.sup_depth_of_inf (F:=Fₙ)
    (covectorForestImage G D a) (covectorForestKernel G J a) (covectorForestImage G J a)
    rfl rfl E Finset.univ (by simpa using hd) hD hJ hJD'
  exact H

theorem covector_forestAmbientSum_pivot_extend {G : SimpleGraph Vₙ} {D J : Finset Vₙ}
    {a : Vₙ → ℚ} {d : ℕ} (hd : d≤n) (H : (covectorForestAmbientSum G D J a).HasDepth Fₙ Finset.univ d)
    {s : Finset Vₙ} (hs : s∈pivots (lexWeight Vₙ) (covectorImageTotal (covectorForestAmbientSum G D J a) 0))
    (hr : s.card<d) :
    ∃ x∉s, insert x s∈pivots (lexWeight Vₙ) (covectorImageTotal (covectorForestAmbientSum G D J a) 0) := by
  apply covector_depth_pivot_extend (covectorForestAmbientSum G D J a) (fun _ => rfl) ?_ hd H hs hr
  intro k x hx
  obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp hx
  obtain ⟨z,hz,rfl⟩ := Submodule.mem_map.mp hu
  let b : Vₙ → Lₙ := fun x => algebraMap ℚ Lₙ (a x)
  change projectDegree Lₙ k (contraction b z+v)=contraction b z+v
  rw [map_add,projectDegree_eq_self G D k (contraction_mem_degreeSpace G D b _ hz),
    projectDegree_eq_self G J k (mem_cycleSpace.mp hv).1]

end ActualSum

#print axioms covector_forestAmbientSum_depth
#print axioms covector_forestAmbientSum_pivot_extend

end HTTrees.Exterior
