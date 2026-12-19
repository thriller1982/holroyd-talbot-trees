module

public import HTTrees.IndependenceSeries
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
public import Mathlib.LinearAlgebra.Finsupp.VectorSpace

@[expose] public section

namespace HTTrees.Exterior

open scoped BigOperators

variable {K V : Type*} [CommRing K] [LinearOrder V]

abbrev VertexSpace (K V : Type*) [CommRing K] := V →₀ K
abbrev E (K V : Type*) [CommRing K] := ExteriorAlgebra K (VertexSpace K V)

noncomputable def faceBasis : Module.Basis (Finset V) K (E K V) :=
  (Finsupp.basisSingleOne : Module.Basis V K (VertexSpace K V)).ExteriorAlgebra

/-- Coordinate span of the given monomial faces. -/
noncomputable def faceSpan (F : Finset (Finset V)) : Submodule K (E K V) :=
  Submodule.span K ((faceBasis : Finset V → E K V) '' (F : Set (Finset V)))

theorem basis_mem_faceSpan {F : Finset (Finset V)} {s : Finset V} (hs : s ∈ F) :
    faceBasis (K := K) s ∈ faceSpan F :=
  Submodule.subset_span ⟨s, hs, rfl⟩

theorem basis_mul_eq_zero {s t : Finset V} (h : ¬ Disjoint s t) :
    faceBasis (K := K) s * faceBasis t = 0 := by
  let bs : Module.Basis V K (VertexSpace K V) := Finsupp.basisSingleOne
  let S : Set.powersetCard V s.card := Set.powersetCard.ofCard (s := s) rfl
  let T : Set.powersetCard V t.card := Set.powersetCard.ofCard (s := t) rfl
  exact ExteriorAlgebra.basis_mul_of_not_disjoint bs S T h

/-- Cross-intersecting monomial families have wedge-annihilating spans. -/
theorem faceSpan_mul_eq_zero {F H : Finset (Finset V)}
    (h : ∀ s ∈ F, ∀ t ∈ H, ¬ Disjoint s t)
    {a b : E K V} (ha : a ∈ faceSpan F) (hb : b ∈ faceSpan H) : a * b = 0 := by
  refine Submodule.span_induction₂ (p := fun x y _ _ => x * y = 0)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ha hb
  · rintro a b ⟨s,hs,rfl⟩ ⟨t,ht,rfl⟩
    exact basis_mul_eq_zero (h s hs t ht)
  · intros; simp
  · intros; simp
  · intro x y z _ _ _ h₁ h₂
    simp [add_mul, h₁, h₂]
  · intro x y z _ _ _ h₁ h₂
    simp [mul_add, h₁, h₂]
  · intro r x y _ _ h₁
    simp [h₁]
  · intro r x y _ _ h₁
    simp [h₁]

/-- Number of members preceding v in increasing order. -/
def position (s : Finset V) (v : V) : ℕ := (s.filter (· < v)).card

noncomputable def contraction (a : V → K) : E K V →ₗ[K] E K V :=
  faceBasis.constr K (fun s => ∑ v ∈ s,
    (((-1 : K) ^ position s v) * a v) • faceBasis (s.erase v))

@[simp] theorem contraction_basis (a : V → K) (s : Finset V) :
    contraction a (faceBasis s) = ∑ v ∈ s,
      (((-1 : K) ^ position s v) * a v) • faceBasis (s.erase v) := by
  unfold contraction
  rw [Module.Basis.constr_basis]

/-- Contraction preserves the span of the independence complex. -/
theorem contraction_mem_forest_span (G : SimpleGraph V) (D : Finset V)
    (a : V → K) {w : E K V} (hw : w ∈ faceSpan (independentFaces G D)) :
    contraction a w ∈ faceSpan (independentFaces G D) := by
  induction hw using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨s,hs,rfl⟩ := hu
    rw [contraction_basis]
    apply Submodule.sum_mem
    intro v hv
    obtain ⟨hsub, hInd⟩ := mem_independentFaces.mp hs
    apply Submodule.smul_mem
    exact basis_mem_faceSpan (mem_independentFaces.mpr
      ⟨(Finset.erase_subset _ _).trans hsub, hInd.mono (Finset.erase_subset _ _)⟩)
  | zero => simp
  | add x y _ _ hx hy => exact map_add (contraction a) x y ▸ Submodule.add_mem _ hx hy
  | smul r x _ hx => exact map_smul (contraction a) r x ▸ Submodule.smul_mem _ r hx

#print axioms faceSpan_mul_eq_zero
#print axioms contraction_mem_forest_span

end HTTrees.Exterior
