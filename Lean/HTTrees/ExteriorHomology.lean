module

public import HTTrees.ExactCover
public import HTTrees.Pencil
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.LinearAlgebra.Dimension.LinearMap

@[expose] public section

namespace HTTrees.ExactCover

variable {K M : Type*} [Field K] [AddCommGroup M] [Module K M]

/-- Every cycle in the lower graded piece has a boundary from
the specified next graded piece. -/
def ExactAt (b : M →ₗ[K] M) (S T : Submodule K M) : Prop :=
  ∀ x ∈ CycleSpace b S, ∃ y ∈ T, b y = x

/-- Use a comap to put the degree-correct boundaries inside the cycles. -/
def Boundaries (b : M →ₗ[K] M) (S T : Submodule K M) : Submodule K (CycleSpace b S) :=
  (T.map b).comap (CycleSpace b S).subtype

abbrev HomologyAt (b : M →ₗ[K] M) (S T : Submodule K M) :=
  CycleSpace b S ⧸ Boundaries b S T

theorem mem_boundaries {b : M →ₗ[K] M} {S T : Submodule K M} {x : CycleSpace b S} :
    x ∈ Boundaries b S T ↔ ∃ y ∈ T, b y = (x : M) := Submodule.mem_map

theorem exactAt_iff_subsingleton (b : M →ₗ[K] M) (S T : Submodule K M) :
    ExactAt b S T ↔ Subsingleton (HomologyAt b S T) := by
  constructor
  · intro h
    have H (x : HomologyAt b S T) : x = 0 := by
      obtain ⟨y,rfl⟩ := (Boundaries b S T).mkQ_surjective x
      exact (Submodule.Quotient.mk_eq_zero _).mpr (mem_boundaries.mpr (h y y.property))
    exact ⟨fun x y => (H x).trans (H y).symm⟩
  · intro h x hx
    let y : CycleSpace b S := ⟨x,hx⟩
    have hy : (Boundaries b S T).mkQ y = 0 := Subsingleton.elim _ _
    exact mem_boundaries.mp ((Submodule.Quotient.mk_eq_zero _).mp hy)

/-- If cycles of the smaller space exhaust homology classes and its
boundaries are exactly the ambient boundaries on those cycles, inclusion
gives an isomorphism of the two homology spaces. -/
noncomputable def inclusionHomologyEquiv (b : M →ₗ[K] M)
    {I J S T : Submodule K M} (hI : I ≤ S) (hJ : J ≤ T)
    (hinj : ∀ x ∈ CycleSpace b I, (∃ y ∈ T, b y = x) → ∃ y ∈ J, b y = x)
    (hsurj : ∀ x ∈ CycleSpace b S, ∃ y ∈ CycleSpace b I, ∃ z ∈ T, b z = x-y) :
    HomologyAt b I J ≃ₗ[K] HomologyAt b S T := by
  let L : CycleSpace b I →ₗ[K] CycleSpace b S :=
    Submodule.inclusion (inf_le_inf_right _ hI)
  let q := (Boundaries b S T).mkQ.comp L
  have H : Boundaries b I J ≤ LinearMap.ker q := by
    intro x hx
    obtain ⟨y,hy,hy'⟩ := mem_boundaries.mp hx
    apply LinearMap.mem_ker.mpr
    exact (Submodule.Quotient.mk_eq_zero _).mpr (mem_boundaries.mpr ⟨y,hJ hy,hy'⟩)
  let F := (Boundaries b I J).liftQ q H
  have hf₁ : Function.Injective F := by
    apply (injective_iff_map_eq_zero F).mpr
    intro x hx
    obtain ⟨u,rfl⟩ := (Boundaries b I J).mkQ_surjective x
    change (Boundaries b S T).mkQ (L u) = 0 at hx
    exact (Submodule.Quotient.mk_eq_zero _).mpr
      (mem_boundaries.mpr (hinj u u.property
        (mem_boundaries.mp ((Submodule.Quotient.mk_eq_zero (Boundaries b S T)).mp hx))))
  have hf₂ : Function.Surjective F := by
    intro y
    obtain ⟨v,rfl⟩ := (Boundaries b S T).mkQ_surjective y
    obtain ⟨u,hu,z,hz,hz'⟩ := hsurj v v.property
    refine ⟨(Boundaries b I J).mkQ ⟨u,hu⟩,?_⟩
    change (Boundaries b S T).mkQ (L ⟨u,hu⟩) = (Boundaries b S T).mkQ v
    symm
    apply eq_of_sub_eq_zero
    rw [← map_sub]
    exact (Submodule.Quotient.mk_eq_zero _).mpr (mem_boundaries.mpr ⟨z,hz,hz'⟩)
  exact LinearEquiv.ofBijective F ⟨hf₁,hf₂⟩

theorem inclusionHomologyEquiv_apply (b : M →ₗ[K] M)
    {I J S T : Submodule K M} (hI : I ≤ S) (hJ : J ≤ T)
    (hinj : ∀ x ∈ CycleSpace b I, (∃ y ∈ T, b y = x) → ∃ y ∈ J, b y = x)
    (hsurj : ∀ x ∈ CycleSpace b S, ∃ y ∈ CycleSpace b I, ∃ z ∈ T, b z = x-y)
    (x : CycleSpace b I) :
    inclusionHomologyEquiv b hI hJ hinj hsurj ((Boundaries b I J).mkQ x) =
      (Boundaries b S T).mkQ (Submodule.inclusion (inf_le_inf_right _ hI) x) := rfl

#print axioms exactAt_iff_subsingleton
#print axioms inclusionHomologyEquiv

end HTTrees.ExactCover
