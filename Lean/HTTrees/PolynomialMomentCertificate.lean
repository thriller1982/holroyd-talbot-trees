module

public import HTTrees.MomentBinom
public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

@[expose] public section

namespace HTTrees.ForestAnalytic

open PowerSeries
open scoped PowerSeries Polynomial

def ratFalling (x : ℚ) (k : ℕ) : ℚ := ∏ j ∈ Finset.range k,(x-(j : ℚ))

theorem ratFalling_succ (x : ℚ) (k : ℕ) :
    ratFalling x (k+1)=ratFalling x k*(x-k) := by
  simp only [ratFalling,Finset.prod_range_succ]

theorem ratFalling_natCast (n k : ℕ) : ratFalling n k = (n.descFactorial k : ℚ) := by
  induction k with
  | zero => simp [ratFalling]
  | succ k ih =>
    rw [ratFalling,Finset.prod_range_succ,← ratFalling,ih,Nat.descFactorial_succ,Nat.cast_mul]
    by_cases h : k ≤ n
    · rw [Nat.cast_sub h,mul_comm]
    · have h' : n<k := by omega
      rw [Nat.descFactorial_eq_zero_iff_lt.mpr h',Nat.cast_zero,zero_mul,mul_zero]

theorem ratFalling_split (x : ℚ) (k l : ℕ) :
    ratFalling x (k+l)=ratFalling x k*ratFalling (x-k) l := by
  unfold ratFalling
  rw [Finset.prod_range_add]
  congr 1
  apply Finset.prod_congr rfl
  intro i hi
  push_cast
  ring

theorem chooseMoment_mul_falling {n K : ℕ} (hK : K≤ n) {j : ℕ} (hj : j ≤ n) :
    chooseMoment n K j*ratFalling n j=chooseMoment n K 0*ratFalling K j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have H := chooseMoment_succ_mul (n:=n) (K:=K) (j:=j) (by omega)
    rw [ratFalling_succ,ratFalling_succ]
    by_cases h : j ≤ K
    · rw [Nat.cast_sub (by omega : j ≤ n),Nat.cast_sub h] at H
      calc
        _ = (chooseMoment n K (j+1)*((n : ℚ)-j))*ratFalling n j := by ring
        _ = (chooseMoment n K j*ratFalling n j)*((K : ℚ)-j) := by rw [H]; ring
        _ = _ := by rw [ih (by omega)]; ring
    · have hn : K<j := by omega
      rw [chooseMoment,ite_eq_right (by omega),zero_mul,ratFalling_natCast,
        Nat.descFactorial_eq_zero_iff_lt.mpr hn,Nat.cast_zero,zero_mul,mul_zero]

theorem chooseMoment_clear_general {n K m j : ℕ} (hK : K≤ n) (hm : m≤ n) (hj : j ≤ m) :
    ratFalling n m*chooseMoment n K j=
      chooseMoment n K 0*ratFalling K j*ratFalling ((n : ℚ)-j) (m-j) := by
  conv_lhs => rw [← Nat.add_sub_of_le hj,ratFalling_split]
  linear_combination ratFalling ((n : ℚ)-j) (m-j)*chooseMoment_mul_falling hK (hj.trans hm)

noncomputable def momentPolynomial (d : ℕ) (W : ℕ → ℚ) : ℚ⟦X⟧ :=
  ∑ l ∈ Finset.range (d+1),C (W l)*X^l

theorem phi_momentPolynomial {n K : ℕ} (hK : K≤ n) (d : ℕ) (W : ℕ → ℚ) :
    phi K n (momentPolynomial d W)=∑ j ∈ Finset.range (d+1),W j*chooseMoment n K j := by
  rw [momentPolynomial,phi_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [phi_C_mul,phi_monomial hK,chooseMoment]

noncomputable def polynomialFalling (P : ℚ[X]) (k : ℕ) : ℚ[X] :=
  ∏ j ∈ Finset.range k,(P-Polynomial.C (j : ℚ))

theorem eval_polynomialFalling (P : ℚ[X]) (k : ℕ) (u : ℚ) :
    (polynomialFalling P k).eval u=ratFalling (P.eval u) k := by
  rw [polynomialFalling,Polynomial.eval_prod,ratFalling]
  simp

theorem natDegree_polynomialFalling {P : ℚ[X]} (hP : P.natDegree≤1) (k : ℕ) :
    (polynomialFalling P k).natDegree≤k := by
  unfold polynomialFalling
  apply (Polynomial.natDegree_prod_le _ _).trans
  calc
    _ ≤ ∑ j ∈ Finset.range k,1 := Finset.sum_le_sum (fun j _ =>
      Polynomial.natDegree_sub_le_of_le hP (show (Polynomial.C (j : ℚ)).natDegree ≤ 1 by simp))
    _ = k := by simp

/-- Cleared transform, regarded as a polynomial of degree ≤ d+1
in the ground set size n, with u the optional affine rank offset. -/
noncomputable def clearedMomentPoly (d : ℕ) (f Y : ℕ → ℚ) (u p : ℚ) : ℚ[X] :=
  ∑ j ∈ Finset.range (d+1),
    ((Polynomial.C (1-p)*Polynomial.X+Polynomial.C u)*Polynomial.C (f j)+Polynomial.C (Y j))*
      polynomialFalling (Polynomial.C p*Polynomial.X) j*
      polynomialFalling (Polynomial.X-Polynomial.C (j : ℚ)) (d-j)

theorem natDegree_clearedMomentPoly (d : ℕ) (f Y : ℕ → ℚ) (u p : ℚ) :
    (clearedMomentPoly d f Y u p).natDegree≤ d+1 := by
  unfold clearedMomentPoly
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro j hj
  have Hj : j ≤  d := by simpa using Finset.mem_range.mp hj
  have Ha : (((Polynomial.C (1-p)*Polynomial.X+Polynomial.C u)*Polynomial.C (f j)+Polynomial.C (Y j)) : ℚ[X]).natDegree≤1 := by
    apply Polynomial.natDegree_add_le_of_degree_le
    · apply (Polynomial.natDegree_mul_le (q:=Polynomial.C (f j))).trans
      rw [Polynomial.natDegree_C,add_zero]
      exact Polynomial.natDegree_add_le_of_degree_le
        ((Polynomial.natDegree_mul_le (p:=Polynomial.C (1-p)) (q:=Polynomial.X)).trans (by simp)) (by simp)
    · simp
  have Hb := natDegree_polynomialFalling
    (P:=Polynomial.C p*Polynomial.X) ((Polynomial.natDegree_mul_le).trans (by simp)) j
  have HD : ((Polynomial.X : ℚ[X])-Polynomial.C (j : ℚ)).natDegree≤1 :=
    (Polynomial.natDegree_sub_le _ _).trans (by simp)
  have Hc := natDegree_polynomialFalling HD (d-j)
  exact (Polynomial.natDegree_mul_le_of_le (Polynomial.natDegree_mul_le_of_le Ha Hb) Hc).trans
    (by omega)

theorem eval_clearedMomentPoly (d : ℕ) (f Y : ℕ → ℚ) (u p n : ℚ) :
    (clearedMomentPoly d f Y u p).eval n =
      ∑ j ∈ Finset.range (d+1),((n*(1-p)+u)*f j+Y j)*
        ratFalling (n*p) j*ratFalling (n-j) (d-j) := by
  simp only [clearedMomentPoly,Polynomial.eval_finsetSum,Polynomial.eval_mul,Polynomial.eval_add,
    eval_polynomialFalling,Polynomial.eval_C,Polynomial.eval_X,Polynomial.eval_sub]
  rw [mul_comm (1-p) n,mul_comm p n]

theorem phi_momentPolynomial_nonneg_of_cert {d K B r : ℕ} {u : ℚ} {f Y : ℕ → ℚ}
    (hd : d≤K+B) (hn : 0<K+B) (hr : (B : ℚ)+u=r)
    (hc : 0≤(clearedMomentPoly d f Y u ((K : ℚ)/((K+B : ℕ) : ℚ))).eval ((K+B : ℕ) : ℚ)) :
    0≤phi K (K+B) (momentPolynomial d (fun i => (r : ℚ)*f i+Y i)) := by
  let n := K+B
  let p : ℚ := (K : ℚ)/n
  have hn' : 0<(n : ℚ) := by positivity
  have hp : (n : ℚ)*p=K := by dsimp [p]; field_simp
  have Hn : (n : ℚ)=(K : ℚ)+B := by exact_mod_cast (show n=K+B from rfl)
  have he : (n : ℚ)*(1-p)+u=r := by linear_combination hr+Hn-hp
  rw [eval_clearedMomentPoly] at hc
  change 0≤∑ j ∈ Finset.range (d+1),(((n : ℚ)*(1-p)+u)*f j+Y j)*
        ratFalling ((n : ℚ)*p) j*ratFalling ((n : ℚ)-j) (d-j) at hc
  rw [hp,he] at hc
  have Hscale : 0<ratFalling n d := by
    unfold ratFalling
    apply Finset.prod_pos
    intro i hi
    have H : i<n := (Finset.mem_range.mp hi).trans_le hd
    exact sub_pos.mpr (by exact_mod_cast H)
  rw [phi_momentPolynomial (Nat.le_add_right K B)]
  apply nonneg_of_mul_nonneg_right (a:=ratFalling n d) _ Hscale
  rw [Finset.mul_sum]
  have Heq : (∑ j ∈ Finset.range (d+1), ratFalling n d*((↑r*f j+Y j)*chooseMoment n K j)) =
      chooseMoment n K 0*(∑ j ∈ Finset.range (d+1),(↑r*f j+Y j)*
        ratFalling K j*ratFalling ((n : ℚ)-j) (d-j)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    have H := chooseMoment_clear_general (Nat.le_add_right K B) hd
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
    linear_combination ((r : ℚ)*f j+Y j)*H
  change 0≤_ at hc
  rw [Heq]
  exact mul_nonneg (by rw [chooseMoment_zero]; positivity) hc

/-- Only the forward differences through the degree can contribute. -/
theorem polynomial_eval_nonneg_of_forward {P : ℚ[X]} {d n₀ n : ℕ}
    (hd : P.natDegree≤ d) (hn : n₀≤ n)
    (h : ∀ s≤ d,0≤(fwdDiff (1 : ℚ))^[s] P.eval (n₀ : ℚ)) : 0≤P.eval (n : ℚ) := by
  let i := n-n₀
  have H : (n : ℚ)=(n₀ : ℚ)+i•(1 : ℚ) := by rw [nsmul_eq_mul,mul_one]; dsimp [i]; rw [Nat.cast_sub hn]; ring
  rw [H,shift_eq_sum_fwdDiff_iter (1 : ℚ) P.eval i (n₀ : ℚ)]
  apply Finset.sum_nonneg
  intro j hj
  by_cases hjd : j ≤  d
  · exact nsmul_nonneg (h j hjd) _
  · rw [Polynomial.fwdDiff_iter_eq_zero_of_degree_lt (show P.natDegree<j by omega),
      Pi.zero_apply,nsmul_zero]

#print axioms phi_momentPolynomial_nonneg_of_cert
#print axioms polynomial_eval_nonneg_of_forward

end HTTrees.ForestAnalytic
