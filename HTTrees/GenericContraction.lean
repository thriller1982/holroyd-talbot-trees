module

public import HTTrees.GenericWedge
public import HTTrees.ExteriorBaseContraction

@[expose] public section

namespace HTTrees.Exterior

open scoped BigOperators

variable {K V : Type*} [Field K] [LinearOrder V]

local notation "Q" => MatrixFunction K V

theorem contraction_embedGround (a : V → K) (u : E K V) :
    contraction (fun v => algebraMap K Q (a v)) (embedGroundExterior u) =
      embedGroundExterior (contraction a u) := by
  simp only [embedGroundExterior_eq_scalarEmbed,contraction_scalarEmbed]

theorem coordinate_embedGround (x : V) (u : E K V) :
    coordinate Q x (embedGroundExterior u) = embedGroundExterior (coordinate K x u) := by
  simp only [embedGroundExterior_eq_scalarEmbed,coordinate_scalarEmbed]

theorem contraction_eq_sum_coordinate {L : Type*} [Field L] [Fintype V] (a : V → L) :
    contraction a = ∑ x : V, a x • coordinate L x := by
  classical
  have he : a = ∑ x : V, a x • (fun v => if v = x then 1 else 0) := by
    funext v
    simp [Finset.sum_ite_eq,Pi.smul_apply,smul_eq_mul,mul_ite]
  have H := congrArg (contractionLinear (K := L) (V := V)) he
  simp only [map_sum,map_smul] at H
  exact H

theorem groundSpan_stable_contractions [Fintype V] {U : Submodule K (E K V)}
    (hU : ∀ a u, u ∈ U → contraction a u ∈ U) :
    ∀ a u, u ∈ groundSpan U → contraction a u ∈ groundSpan U := by
  intro a u hu
  rw [contraction_eq_sum_coordinate]
  simp only [LinearMap.sum_apply,LinearMap.smul_apply]
  apply Submodule.sum_mem
  intro x _
  apply Submodule.smul_mem
  induction hu using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨v,hv,rfl⟩ := hu
    rw [coordinate_embedGround]
    exact Submodule.subset_span ⟨coordinate K x v,hU _ _ hv,rfl⟩
  | zero => simp
  | add v w _ _ hv hw => exact map_add (coordinate Q x) v w ▸ Submodule.add_mem _ hv hw
  | smul c v _ hv => exact map_smul (coordinate Q x) c v ▸ Submodule.smul_mem _ c hv

theorem generic_pivots_erase_closed [Fintype V] {U : Submodule K (E K V)}
    (hU : ∀ a u, u ∈ U → contraction a u ∈ U) {s : Finset V}
    (hs : s ∈ pivots (lexWeight V) ((groundSpan U).map (genericExterior (K := K)).toLinearMap)) (x : V) :
    s.erase x ∈ pivots (lexWeight V) ((groundSpan U).map (genericExterior (K := K)).toLinearMap) := by
  let f : VertexSpace Q V →ₗ[Q] VertexSpace Q V := genericVertex (K := K) (V := V)
  have hc : ∀ a u, u ∈ groundSpan U → contraction a u ∈ groundSpan U :=
    groundSpan_stable_contractions hU
  have hc' := contraction_stable_map f hc
  exact pivots_erase_closed _ _ (fun y u hu => hc' _ _ hu) hs x

#print axioms generic_pivots_erase_closed

end HTTrees.Exterior
