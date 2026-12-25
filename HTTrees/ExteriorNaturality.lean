module

public import HTTrees.ExteriorLeibniz
public import HTTrees.ExteriorTwoCovectors

@[expose] public section

namespace HTTrees.Exterior

variable {K V W : Type*} [CommRing K] [LinearOrder V] [LinearOrder W]

noncomputable def evalCovector (a : V → K) : VertexSpace K V →ₗ[K] K :=
  (Finsupp.basisSingleOne : Module.Basis V K (VertexSpace K V)).constr K a

omit [LinearOrder V] in
@[simp] theorem evalCovector_single_one (a : V → K) (x : V) :
    evalCovector a (Finsupp.single x 1) = a x := by
  unfold evalCovector
  exact Module.Basis.constr_basis _ _ _ _

@[simp] theorem contraction_one (a : V → K) : contraction a (1 : E K V) = 0 := by
  rw [← faceBasis_empty (K := K) (V := V), contraction_basis, Finset.sum_empty]

theorem contraction_mul_iota (a : V → K) (v : VertexSpace K V) (w : E K V) :
    contraction a (ExteriorAlgebra.ι K v * w) =
      evalCovector a v • w - ExteriorAlgebra.ι K v * contraction a w := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add v u hv hu =>
    simp only [map_add,add_mul,hv,hu,add_smul]
    abel
  | single x c =>
    rw [← Finsupp.smul_single_one, map_smul, map_smul, evalCovector_single_one,
      smul_mul_assoc,map_smul,show ExteriorAlgebra.ι K (Finsupp.single x 1) = generator K x from rfl,
      contraction_mul_generator, smul_sub, smul_smul, smul_eq_mul, smul_mul_assoc]

noncomputable def pullCovector (a : W → K) (f : VertexSpace K V →ₗ[K] VertexSpace K W) : V → K :=
  fun x => evalCovector a (f (Finsupp.single x 1))

/-- Covector contraction is natural for linear changes of vertex basis. -/
theorem contraction_map (a : W → K) (f : VertexSpace K V →ₗ[K] VertexSpace K W)
    (u : E K V) :
    contraction a (ExteriorAlgebra.map f u) =
      ExteriorAlgebra.map f (contraction (pullCovector a f) u) := by
  have H : (contraction a).comp (ExteriorAlgebra.map f).toLinearMap =
      (ExteriorAlgebra.map f).toLinearMap.comp (contraction (pullCovector a f)) := by
    apply (faceBasis (K := K) (V := V)).ext
    intro s
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply,faceBasis_eq_prod]
    have hList (l : List V) :
        contraction a (ExteriorAlgebra.map f (l.map (generator K)).prod) =
          ExteriorAlgebra.map f (contraction (pullCovector a f) (l.map (generator K)).prod) := by
      induction l with
      | nil => simp
      | cons x l ih =>
        simp only [List.map_cons,List.prod_cons,map_mul,contraction_mul_generator,map_sub,map_smul]
        rw [generator,ExteriorAlgebra.map_apply_ι,contraction_mul_iota,ih]
        rfl
    exact hList _
  exact DFunLike.congr_fun H u

/-- Stability under all contractions is preserved by any vertex map. -/
theorem contraction_stable_map (f : VertexSpace K V →ₗ[K] VertexSpace K W)
    {U : Submodule K (E K V)} (hU : ∀ a u, u ∈ U → contraction a u ∈ U) :
    ∀ a w, w ∈ U.map (ExteriorAlgebra.map f).toLinearMap →
      contraction a w ∈ U.map (ExteriorAlgebra.map f).toLinearMap := by
  intro a w hw
  obtain ⟨u,hu,rfl⟩ := Submodule.mem_map.mp hw
  refine Submodule.mem_map.mpr ⟨contraction (pullCovector a f) u,hU _ _ hu,?_⟩
  exact (contraction_map a f u).symm

#print axioms contraction_map

end HTTrees.Exterior
