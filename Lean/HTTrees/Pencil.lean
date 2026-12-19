module

public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

@[expose] public section

namespace HTTrees.Exterior

variable {K M N : Type*} [Field K] [IsAlgClosed K]
  [AddCommGroup M] [Module K M] [FiniteDimensional K M]
  [AddCommGroup N] [Module K N]

/-- The determinant-pencil obstruction in Section 1. After composing with
the fixed isomorphism, an eigenvector supplies the forbidden parameter. -/
theorem subsingleton_of_surjective_pencil (δ : M →ₗ[K] N) (e : M ≃ₗ[K] N)
    (h : ∀ c : K, Function.Surjective (⇑(δ + c • e.toLinearMap) : M → N)) : Subsingleton M := by
  by_contra hn
  let inst : Nontrivial M := not_subsingleton_iff_nontrivial.mp hn
  let f : Module.End K M := e.symm.toLinearMap.comp δ
  obtain ⟨c, hc⟩ := f.exists_eigenvalue
  obtain ⟨x, hx⟩ := hc.exists_hasEigenvector
  have hsurj : Function.Surjective (f + (-c) • (LinearMap.id : M →ₗ[K] M)) := by
    intro y
    obtain ⟨z, hz⟩ := h (-c) (e y)
    refine ⟨z, ?_⟩
    simpa [f] using congrArg e.symm hz
  have hinj := LinearMap.injective_iff_surjective.mpr hsurj
  have hz : (f + (-c) • (LinearMap.id : M →ₗ[K] M)) x = 0 := by
    simp [hx.apply_eq_smul]
  exact hx.2 (hinj (hz.trans (map_zero _).symm))

#print axioms subsingleton_of_surjective_pencil

end HTTrees.Exterior
