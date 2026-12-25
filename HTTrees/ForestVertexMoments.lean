module

public import HTTrees.ForestMiddleMomentFinal
public import HTTrees.ForestE3

@[expose] public section

namespace HTTrees.ForestAnalytic

open PowerSeries
open scoped PowerSeries

variable {V : Type*} [DecidableEq V]

noncomputable def vertexMomentL (G : SimpleGraph V) (D : Finset V) (v : V) (r : ℕ)
    (F : ℚ⟦X⟧) : ℚ :=
  coeff r (X*independenceSeries G (outsideClosed G D v) X*momentSubst F)

theorem vertexMomentL_eq_phi (G : SimpleGraph V) (D : Finset V) (v : V) {r : ℕ}
    (hr : 0<r) (F : ℚ⟦X⟧) :
    vertexMomentL G D v r F =
      phi (r-1) (2*r-1) (F*forestH G (outsideClosed G D v) ((2*r-1 : ℕ) : ℤ)) := by
  let J := outsideClosed G D v
  have H := forest_phi_actual_coeff G J (hKM:=show r-1≤2*r-1 by omega) F
  rw [mul_comm (forestH G J ((2*r-1 : ℕ) : ℤ)) F] at H
  rw [vertexMomentL,mul_assoc]
  conv_lhs => rw [← show r-1+1=r by omega,coeff_succ_X_mul]
  exact H.symm

theorem forestH_above (G : SimpleGraph V) (D : Finset V) (m : ℤ) :
    forestH G D m = (1-X)*forestH G D (m-1) := by
  rw [forestH_lower,mul_left_comm,q_mul_geom,mul_one]

noncomputable def vertexDifference (G : SimpleGraph V) (D : Finset V) (v : V) (m : ℤ) :
    ℚ⟦X⟧ := forestH G (D.erase v) m-forestH G (outsideClosed G D v) m

theorem vertexDifference_coeffNN {G : SimpleGraph V} (hG : G.IsAcyclic)
    {D : Finset V} {v : V} (hv : v∈D) {m : ℤ} (hm : IsAdmissible G D m) :
    CoeffNN (vertexDifference G D v (m-1)) := by
  have HS : outsideClosed G D v⊆D.erase v := by
    intro x hx
    obtain ⟨h1,h2,h3⟩ := mem_outsideClosed.mp hx
    exact Finset.mem_erase.mpr ⟨h2,h1⟩
  have H := forestCoefficientComparison_of_acyclic hG _ _ _ HS (hm.outsideClosed hv) (hm.erase v)
  intro i
  rw [vertexDifference]
  exact H i

theorem forestH_vertex_decompose {G : SimpleGraph V} {D : Finset V} {v : V}
    (hv : v∈D) (m : ℤ) :
    forestH G D m =
      forestH G (outsideClosed G D v) (m-1)+(1-X)*vertexDifference G D v (m-1) := by
  rw [forestH_delete G D hv,forestH_above G (D.erase v) m,vertexDifference]
  ring

/-- Exact split of L_r(t*g) into the vertex and nonvertex
transforms, with their two distinct binomial depths. -/
theorem momentL_vertex_decompose {G : SimpleGraph V} {D : Finset V} {v : V}
    (hv : v∈D) {r : ℕ} (hr : 0<r) (F : ℚ⟦X⟧) :
    momentL G D r (X*F) =
      phi (r-1) (2*r-2) (F*vertexDifference G D v (2*r-1 : ℤ))+
        vertexMomentL G D v r F := by
  rw [momentL_eq_phi,mul_assoc]
  have H := phi_X_mul (r-1) (2*r-1) (F*forestH G D (2*r))
  rw [show r-1+1=r by omega,show 2*r-1+1=2*r by omega] at H
  rw [H,forestH_vertex_decompose hv,mul_add,phi_add,vertexMomentL_eq_phi G D v hr]
  have Hm : ((2*r-1 : ℕ) : ℤ)=(2*r-1 : ℤ) := by
    push_cast [Nat.cast_sub (show 1≤2*r by omega)]
    rfl
  rw [Hm]
  have H' : F*((1-X)*vertexDifference G D v (2*r-1)) =
      (1-X)*(F*vertexDifference G D v (2*r-1)) := by ring
  rw [H',← show 2*r-2+1=2*r-1 by omega,phi_pascal (by omega : r-1≤2*r-2)]
  ac_rfl

#print axioms momentL_vertex_decompose
#print axioms vertexDifference_coeffNN

end HTTrees.ForestAnalytic
