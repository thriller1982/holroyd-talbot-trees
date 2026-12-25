module

public import HTTrees.TreeJ2Dyadic

@[expose] public section

namespace HTTrees.Exterior

open ForestAnalytic Section8 PowerSeries
open scoped PowerSeries Polynomial

variable {V : Type*} [LinearOrder V]

def j2f₃ : Weight := Section8.weight fun j => (1,-1-j,j,0)

theorem j2Measure_add (G : SimpleGraph V) (D : Finset V) (v : V) (r : ℕ)
    (j : Fin 2) (f g : ℚ⟦X⟧) :
    j2Measure G D v r j (f+g)=j2Measure G D v r j f+j2Measure G D v r j g := by
  simp only [j2Measure,add_mul,phi_add]

theorem j2Measure_sub (G : SimpleGraph V) (D : Finset V) (v : V) (r : ℕ)
    (j : Fin 2) (f g : ℚ⟦X⟧) :
    j2Measure G D v r j (f-g)=j2Measure G D v r j f-j2Measure G D v r j g := by
  simp only [j2Measure,sub_mul,phi_sub]

theorem j2Measure_C_mul (G : SimpleGraph V) (D : Finset V) (v : V) (r : ℕ)
    (j : Fin 2) (c : ℚ) (f : ℚ⟦X⟧) :
    j2Measure G D v r j (C c*f)=c*j2Measure G D v r j f := by
  simp only [j2Measure,mul_assoc,phi_C_mul]

theorem j2_delete_bracket_upper {G : SimpleGraph V} {D : Finset V} {v : V}
    (hv : v∈D) {r i : ℕ} (hr : 62≤r) (hi : i≤4096)
    (hLaurent : momentL G D r 1≤5*momentL G D r X) :
    atomicQuotaMass (forestH G (D.erase v) (2*r-1:ℤ)) r (r-2) ((i:ℚ)/4096) ≤
      j2Measure G D v r 0 (intPolyToSeries (bracketPoly j2f₃ 0 i)) +
      j2Measure G D v r 1 (intPolyToSeries (bracketPoly j2f₃ 1 i)) := by
  let L := initialGridPoly 12 i
  have E := j2_delete_two_dyadic (G:=G) hv hr (d:=12) (i:=i) (by decide) hi
  change atomicQuotaMass _ r (r-2) ((i:ℚ)/4096) =
    momentL G D r ((1-X)*L)-j2Measure G D v r 1 ((1-X)*L) at E
  rw [E]
  by_cases H : i=4096
  · subst i
    have Dp : dyadicPrefixPoly 12 4096=1 := dyadicPrefixPoly_full 12
    have LL : L=1 := by
      change initialGridPoly 12 4096=1
      rw [← intPolyToSeries_dyadic,Dp,map_one]
    have I5 : intPolyToSeries (5:ℤ[X])=5 := map_ofNat _ _
    have P2 : intPolyToSeries (2:ℤ[X])=2 := map_ofNat _ _
    have P4 : intPolyToSeries (4:ℤ[X])=4 := map_ofNat _ _
    have I4 : (C (4:ℚ):ℚ⟦X⟧)=4 := map_ofNat _ _
    have I3 : (C (3:ℚ):ℚ⟦X⟧)=3 := map_ofNat _ _
    have B0 : intPolyToSeries (bracketPoly j2f₃ 0 4096)=C (4:ℚ) := by
      norm_num [bracketPoly,j2f₃,Section8.weight,Dp,Polynomial.divX_one,I3,I4,I5,P2,P4]
    have B1 : intPolyToSeries (bracketPoly j2f₃ 1 4096)=C (3:ℚ)+X := by
      norm_num [bracketPoly,j2f₃,Section8.weight,Dp,Polynomial.divX_one,I3,I4,I5,P2,P4]; ring
    rw [LL,mul_one,map_sub,j2Measure_sub,B0,B1,j2Measure_add,
      ← mul_one (C (4:ℚ)),← mul_one (C (3:ℚ)),j2Measure_C_mul,j2Measure_C_mul]
    have T := j2Measure_total (G:=G) hv (by omega : 0<r) (1:ℚ⟦X⟧)
    rw [Fin.sum_univ_two,mul_one] at T
    linarith only [hLaurent,T]
  · have Hlt : i<4096 := by omega
    let L' := intPolyToSeries (dyadicPrefixPoly 12 i).divX
    have LL : X*L'=L := by
      change X*L'=initialGridPoly 12 i
      rw [← intPolyToSeries_dyadic]
      change X*intPolyToSeries (dyadicPrefixPoly 12 i).divX = _
      rw [← intPolyToSeries_X,← map_mul,dyadicPrefixPoly_divX_below Hlt]
    have B0 : intPolyToSeries (bracketPoly j2f₃ 0 i)=(1-X)*L' := by
      apply mul_left_cancel₀ (PowerSeries.X_ne_zero (R:=ℚ))
      rw [bracketSeries_below j2f₃ 0 Hlt]
      change successWeight j2f₃ 0*L=X*((1-X)*L')
      rw [← LL]
      simp [successWeight,j2f₃,Section8.weight]
      ring
    have B1 : intPolyToSeries (bracketPoly j2f₃ 1 i)=(1-X)^2*L' := by
      apply mul_left_cancel₀ (PowerSeries.X_ne_zero (R:=ℚ))
      rw [bracketSeries_below j2f₃ 1 Hlt]
      change successWeight j2f₃ 1*L=X*((1-X)^2*L')
      rw [← LL]
      simp [successWeight,j2f₃,Section8.weight]
      have C2 : (C (2:ℚ) : ℚ⟦X⟧)=2 := map_ofNat _ _
      rw [C2]
      ring
    rw [B0,B1,← LL,show (1-X)*(X*L')=X*((1-X)*L') by ring,
      ← j2Measure_total (G:=G) hv (by omega)]
    rw [Fin.sum_univ_two,add_sub_assoc,← j2Measure_sub]
    rw [show (1-X)*L'-X*((1-X)*L')=(1-X)^2*L' by ring]

#print axioms j2_delete_bracket_upper

end HTTrees.Exterior
