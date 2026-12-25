module

public import HTTrees.ExteriorHomotopy

@[expose] public section

namespace HTTrees.Exterior

open scoped BigOperators

variable {K V : Type*} [CommRing K] [LinearOrder V]

noncomputable def contractionLinear : (V → K) →ₗ[K] (E K V →ₗ[K] E K V) where
  toFun := contraction
  map_add' a b := by
    apply (faceBasis (K := K) (V := V)).ext
    intro s
    simp [Pi.add_apply, mul_add, add_smul, Finset.sum_add_distrib]
  map_smul' c a := by
    apply (faceBasis (K := K) (V := V)).ext
    intro s
    simp only [RingHom.id_apply, contraction_basis, LinearMap.smul_apply, Pi.smul_apply,
      smul_eq_mul, Finset.smul_sum, smul_smul]
    apply Finset.sum_congr rfl
    intro v hv
    congr 1
    ac_rfl

noncomputable def insertCombination (c d : K) (x y : V) : E K V →ₗ[K] E K V :=
  c • insertOperator K x + d • insertOperator K y

theorem contraction_insertCombination (a : V → K) (c d : K) (x y : V) (w : E K V) :
    contraction a (insertCombination c d x y w) +
      insertCombination c d x y (contraction a w) = (c * a x + d * a y) • w := by
  calc
    _ = c • (contraction a (insertOperator K x w) + insertOperator K x (contraction a w)) +
        d • (contraction a (insertOperator K y w) + insertOperator K y (contraction a w)) := by
      simp only [insertCombination, LinearMap.add_apply, LinearMap.smul_apply,
        map_add, map_smul, smul_add]
      abel
    _ = _ := by
      rw [contraction_insert, contraction_insert, smul_smul, smul_smul, add_smul]

/-- Simultaneous local contracting homotopy for the second covector on
the first kernel, on a domain containing the two isolated vertices.
The nonzero minor is the leaf-pair hypothesis of §1. -/
theorem second_contraction_exact_on_first_kernel_of_isolated_pair
    {L : Type*} [Field L] (G : SimpleGraph V) (D : Finset V)
    {x y : V} (hx : x ∈ D) (hy : y ∈ D)
    (hix : ∀ z ∈ D, ¬ G.Adj x z) (hiy : ∀ z ∈ D, ¬ G.Adj y z)
    (a b : V → L) (hminor : a x * b y - a y * b x ≠ 0)
    {w : E L V} (hw : w ∈ faceSpan (independentFaces G D))
    (hza : contraction a w = 0) (hzb : contraction b w = 0) :
    ∃ z ∈ faceSpan (independentFaces G D), contraction a z = 0 ∧ contraction b z = w := by
  let Δ := a x * b y - a y * b x
  let c := -a y / Δ
  let d := a x / Δ
  have ha : c * a x + d * a y = 0 := by
    dsimp [c,d]
    field_simp [show Δ ≠ 0 from hminor]; ring
  have hb : c * b x + d * b y = 1 := by
    dsimp [c,d]
    field_simp [show Δ ≠ 0 from hminor]
    dsimp [Δ]
    ring
  refine ⟨insertCombination c d x y w, ?_, ?_, ?_⟩
  · exact Submodule.add_mem _ (Submodule.smul_mem _ _ (insertOperator_mem_of_isolated G D hx hix hw))
      (Submodule.smul_mem _ _ (insertOperator_mem_of_isolated G D hy hiy hw))
  · have hh := contraction_insertCombination a c d x y w
    simpa [hza, ha] using hh
  · have hh := contraction_insertCombination b c d x y w
    simpa [hzb, hb] using hh

#print axioms second_contraction_exact_on_first_kernel_of_isolated_pair

end HTTrees.Exterior
