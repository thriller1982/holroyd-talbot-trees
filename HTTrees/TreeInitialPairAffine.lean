module

public import HTTrees.TreeDegreePhiPairs
public import HTTrees.ForestTemplateMix

@[expose] public section

namespace HTTrees.Exterior

open ForestAnalytic PowerSeries
open scoped PowerSeries

/-- The uniform lower affine minorant for the square moment used in P1. -/
theorem initial_pair_two_affine (K B : ℕ) (hb : 60≤B) :
    (76/100)*phi K (K+B) X-(147/1000)*phi K (K+B) 1≤phi K (K+B) (X^2) := by
  let n := K+B
  let p : ℚ := (K:ℚ)/n
  let q : ℚ := if K=0 then 0 else (K:ℚ)*((K:ℚ)-1)/((n:ℚ)*((n:ℚ)-1))
  have C := chooseMoments_two_normalized (K:=K) (B:=B) (by omega)
  change chooseMoment n K 1=chooseMoment n K 0*p ∧ chooseMoment n K 2=chooseMoment n K 0*q at C
  have E := templateMoment_two_deficit (K:=K) (B:=B) (by omega)
  change p^2-q≤(4/27)/((B:ℚ)-1) at E
  have Z : (4/27:ℚ)/((B:ℚ)-1)≤(147/1000)-(38/100)^2 := by
    have H : (60:ℚ)≤B := by exact_mod_cast hb
    apply (div_le_iff₀ (by linarith : 0<(B:ℚ)-1)).mpr
    linarith
  have T : (76/100)*p-147/1000≤q := by
    nlinarith only [E.trans Z,sq_nonneg (p-38/100)]
  have eq (j : ℕ) : chooseMoment n K j=phi K (K+B) (X^j) := by
    rw [phi_monomial (Nat.le_add_right K B),chooseMoment]
  rw [← eq 2,← pow_one (X:ℚ⟦X⟧),← eq 1,← show (X^0:ℚ⟦X⟧)=1 by simp,← eq 0,C.1,C.2]
  have C0 : 0≤chooseMoment n K 0 := by rw [chooseMoment_zero]; positivity
  convert mul_le_mul_of_nonneg_left T C0 using 1 <;> ring

theorem initial_pair_two_affine_mixture {K B : ℕ} (hb : 60≤B) {H : ℚ⟦X⟧}
    (hH : CoeffNN H) :
    (76/100)*phi K (K+B) (X*H)-(147/1000)*phi K (K+B) H≤phi K (K+B) (X^2*H) := by
  rw [mul_comm X H,mul_comm (X^2) H,← mul_one H,
    phi_mixture (Nat.le_add_right K B),phi_mixture (Nat.le_add_right K B),
    phi_mixture (Nat.le_add_right K B),Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
  simp only [mul_one]
  apply Finset.sum_le_sum
  intro i hi
  rw [show K+B-i=K-i+B by have hi' := Finset.mem_range.mp hi; omega]
  have I := mul_le_mul_of_nonneg_left (initial_pair_two_affine (K-i) B hb) (hH i)
  convert I using 1 <;> ring

#print axioms initial_pair_two_affine_mixture

theorem initial_pair_tau_upper {K B : ℕ} (h : K≤B) (hb : 60≤B) {H : ℚ⟦X⟧}
    (hH : CoeffNN H) : phi K (K+B) (H*momentX)≤(253/1000)*phi K (K+B) H := by
  rw [← mul_one H,phi_mixture (Nat.le_add_right K B),phi_mixture (Nat.le_add_right K B),Finset.mul_sum]
  simp only [mul_one]
  apply Finset.sum_le_sum
  intro i hi
  rw [show K+B-i=K-i+B by have hi' := Finset.mem_range.mp hi; omega]
  have H' : (60:ℚ)≤B := by exact_mod_cast hb
  have E : (B:ℚ)/(2*(2*(B:ℚ)-1))≤253/1000 := by
    apply (div_le_iff₀ (by linarith : 0<2*(2*(B:ℚ)-1))).mpr
    linarith
  have W := (degree_phi_pair (K-i) B (by omega) (by omega)).trans
    (mul_le_mul_of_nonneg_right E (phi_nonneg _ _ coeffNN_one))
  exact (mul_le_mul_of_nonneg_left W (hH i)).trans_eq (by ring)

theorem initial_pair_tau_diff {K B : ℕ} (h : K≤B) (hb : 60≤B)
    {A D R : ℚ⟦X⟧} (hA : CoeffNN A) (hD : CoeffNN D)
    (hRA : CoeffNN (R-A)) (hRD : CoeffNN (R-D))
    (hAD : phi K (K+B) A≤phi K (K+B) D) :
    |phi K (K+B) (D*momentX)-phi K (K+B) (A*momentX)|≤
      (253/1000)*(phi K (K+B) R+phi K (K+B) D-phi K (K+B) A)-
        phi K (K+B) (R*momentX) := by
  have Ua := initial_pair_tau_upper h hb hA
  have Ud := initial_pair_tau_upper h hb hD
  have Va := initial_pair_tau_upper h hb hRA
  have Vd := initial_pair_tau_upper h hb hRD
  rw [sub_mul,phi_sub,phi_sub] at Va Vd
  apply abs_le.mpr
  constructor <;> linarith only [Ua,Ud,Va,Vd,hAD]

#print axioms initial_pair_tau_diff

end HTTrees.Exterior
