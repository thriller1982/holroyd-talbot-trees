module

public import HTTrees.TreeJ7BracketWeights

@[expose] public section

namespace HTTrees.Exterior

open ForestAnalytic Section8 PowerSeries
open scoped PowerSeries BigOperators

variable {V : Type*} [LinearOrder V]

theorem j7_full_delete_bracket_upper {G : SimpleGraph V} {D : Finset V} {v : V}
    (hv : v∈D) {r i : ℕ} (hr : 62≤r) (hi : i≤4096) (Q : ℤ⟦X⟧)
    (hP : 0≤momentL G D r X) (hLaurent : momentL G D r 1≤5*momentL G D r X) :
    let R := dimensionNormalize (2*r-1) Q
    let H := forestH G (D.erase v) (2*r-1:ℤ)+dimensionNormalize (2*r-1) (X*Q)
    atomicQuotaMass H r (r-3) ((i:ℚ)/4096) / momentL G D r X≤
      j7BracketMass G D v r R (crossWeight j7f₃) i := by
  let R := dimensionNormalize (2*r-1) Q
  let H := forestH G (D.erase v) (2*r-1:ℤ)+dimensionNormalize (2*r-1) (X*Q)
  let L := initialGridPoly 12 i
  let f := crossWeight j7f₃
  have E := j7_full_deletion_phi (G:=G) hv hr Q L
  change phi r (2*r-3) (H*L)=momentL G D r ((1-X)^2*L)-j7Measure G D v r R 1 ((1-X)^2*L) at E
  have K : atomicQuotaMass H r (r-3) ((i:ℚ)/4096)=phi r (2*r-3) (H*L) := by
    rw [show (4096:ℚ)=2^12 by norm_num,initial_grid_mass_eq_phi H 12 i hi (by omega) (by omega),
      show r+(r-3)=(2*r-3) by omega]
  change atomicQuotaMass H r (r-3) ((i:ℚ)/4096) / momentL G D r X≤j7BracketMass G D v r R f i
  rw [K,E,j7BracketMass_pair]
  apply div_le_div_of_nonneg_right _ hP
  let U := intPolyToSeries (bracketPoly f 0 i)
  let W := intPolyToSeries (bracketPoly f 1 i)
  let q : ℚ⟦X⟧ := 1-X
  have F0 : successWeight f 0=q^2 := by
    rcases j7_success_weights with ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,H0,_,_,_⟩
    exact H0
  have F1 : successWeight f 1=q^3 := by
    rcases j7_success_weights with ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,H1,_,_⟩
    exact H1
  have K0 : f 0 (-1)=1 := by decide
  have K1 : f 1 (-1)=1 := by decide
  change momentL G D r (q^2*L)-j7Measure G D v r R 1 (q^2*L) ≤
    j7Measure G D v r R 0 U+j7Measure G D v r R 1 W
  have sumU : j7Measure G D v r R 0 U+j7Measure G D v r R 1 U=momentL G D r (X*U) := by
    have H := j7_measure_total (G:=G) hv (by omega : 0<r) R U
    rwa [Fin.sum_univ_two] at H
  have ⟨HU,HW⟩ : (∃ extra : ℚ⟦X⟧,
      X*U=q^2*L+extra ∧ X*W=q^3*L+extra ∧ 0≤momentL G D r extra) := by
    by_cases h : i=4096
    · subst i
      refine ⟨5*X-1,?_,?_,?_⟩
      · change X*intPolyToSeries (bracketPoly f 0 4096)=_
        rw [bracketSeries_full,F0,K0,Int.cast_one,map_one,one_mul]
      · change X*intPolyToSeries (bracketPoly f 1 4096)=_
        rw [bracketSeries_full,F1,K1,Int.cast_one,map_one,one_mul]
      · have d : (5:ℚ⟦X⟧)*X=(5:ℚ) • X := by rw [Algebra.smul_def]; rfl
        rw [map_sub,d,map_smul,smul_eq_mul]
        linarith only [hLaurent]
    · refine ⟨0,?_,?_,by rw [map_zero]⟩
      · change X*intPolyToSeries (bracketPoly f 0 i)=_
        rw [bracketSeries_below f 0 (by omega),F0,add_zero]
      · change X*intPolyToSeries (bracketPoly f 1 i)=_
        rw [bracketSeries_below f 1 (by omega),F1,add_zero]
  obtain ⟨Ue,We,Pe⟩ := HW
  have Eq : W=U-q^2*L := by
    apply mul_left_cancel₀ (PowerSeries.X_ne_zero (R:=ℚ))
    rw [mul_sub,Ue,We]
    dsimp [q]
    ring
  rw [Eq,j7Measure_sub,← add_sub_assoc,sumU,Ue,map_add]
  linarith only [Pe]

#print axioms j7_full_delete_bracket_upper

end HTTrees.Exterior
