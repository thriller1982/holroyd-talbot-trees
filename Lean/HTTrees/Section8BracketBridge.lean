module

public import HTTrees.Section8DyadicPolynomials
public import HTTrees.Section8LinearRows
public import Mathlib.Algebra.Polynomial.Inductions

@[expose] public section

namespace HTTrees.Section8

open PowerSeries
open scoped Polynomial PowerSeries BigOperators

noncomputable def bracketPoly (f : Weight) (g : Int) (k : ℕ) : ℤ[X] :=
  let P := dyadicPrefixPoly 12 k
  Polynomial.C (f g (-1)) * P.divX + Polynomial.C (f g 0) * P +
    Polynomial.C (f g 1) * (Polynomial.X * P) +
    Polynomial.C (f g 2) * (Polynomial.X * (Polynomial.X * P)) +
    Polynomial.C (if k=4096 then 5*f g (-1) else 0)

theorem coeff_X_mul_shift (P : ℤ[X]) (h : ℕ) :
    (Polynomial.X*P).coeff h = if 1≤h then P.coeff (h-1) else 0 := by
  cases h <;> simp [Polynomial.coeff_X_mul]

theorem coeff_XX_mul_shift (P : ℤ[X]) (h : ℕ) :
    (Polynomial.X*(Polynomial.X*P)).coeff h = if 2≤h then P.coeff (h-2) else 0 := by
  cases h with
  | zero => simp
  | succ h => cases h <;> simp [Polynomial.coeff_X_mul]

theorem bracketPoly_natDegree_le (f : Weight) (g : Int) (k : ℕ) :
    (bracketPoly f g k).natDegree ≤ 14 := by
  let P := dyadicPrefixPoly 12 k
  have P0 : P.natDegree≤12 := dyadicPrefixPoly_natDegree_le 12 k
  have P0' := dyadicPrefixPoly_natDegree_le 12 k
  have Xdeg : (Polynomial.X : ℤ[X]).natDegree=1 := Polynomial.natDegree_X
  have shift (Q : ℤ[X]) (d : ℕ) (H : Q.natDegree≤d) :
      (Polynomial.X*Q).natDegree≤d+1 :=
    (Polynomial.natDegree_mul_le ..).trans (by rw [Xdeg]; omega)
  have pd (a : Int) (Q : ℤ[X]) (H : Q.natDegree≤14) :
      (Polynomial.C a*Q).natDegree≤14 :=
    (Polynomial.natDegree_mul_le ..).trans (by simpa using H)
  have add (A B : ℤ[X]) (hA : A.natDegree≤14) (hB : B.natDegree≤14) :
      (A+B).natDegree≤14 := Polynomial.natDegree_add_le_of_degree_le hA hB
  exact add _ _ (add _ _ (add _ _ (add _ _
    (pd _ _ ((Polynomial.natDegree_divX_le ..).trans (by omega)))
    (pd _ _ (by omega))) (pd _ _ ((shift P 12 P0).trans (by decide))))
    (pd _ _ (shift _ 13 (shift P 12 P0)))) (by rw [Polynomial.natDegree_C]; decide)

theorem bracket_get_ordinary (s : System) (f : Weight) (k : ℕ) (i : Fin s.nvar) :
    (bracket s f k).get i.val = 0 := by
  unfold bracket
  rw [row_get_of _ _ _ (s.ordinary_index_lt i),ite_eq_left i.isLt]

theorem bracket_get_moment (s : System) (f : Weight) (k : ℕ) (g : Fin s.groups) (h : Fin 16) :
    (bracket s f k).get (s.nvar+g.val*16+h.val) =
      if h.val=15 then 0 else scale * (bracketPoly f g.val k).coeff h.val := by
  unfold bracket
  rw [row_get_of _ _ _ (s.moment_index_lt g h)]
  have H := h.isLt
  have E : ((s.nvar+g.val*16+h.val:ℕ):Int)-(s.nvar:Int)=(g.val:Int)*16+h.val := by
    push_cast
    ring
  have Mod : ((g.val:Int)*16+h.val)%16=(h.val:Int) := by omega
  have Div : ((g.val:Int)*16+h.val)/16=(g.val:Int) := by omega
  have N : ¬s.nvar+g.val*16+h.val<s.nvar := by omega
  simp only [N,ite_false,E,Mod,Div]
  by_cases HH : h.val=15
  · simp [HH]
  · have HH' : (h.val:Int) ≠ 15 := by omega
    rw [ite_eq_right HH,ite_eq_right HH']
    congr 1
    have Z1 : ¬(h.val:Int)-(-1)<0 := by omega
    have Z2 : ((h.val:Int)-(-1)).toNat=h.val+1 := by omega
    have S1 : ((h.val:Int)-1).toNat=h.val-1 := by omega
    have S2 : ((h.val:Int)-2).toNat=h.val-2 := by omega
    have hc : ((h.val:Int)=0) ↔ h.val=0 := by omega
    have G1 : ((h.val:Int)-1<0) ↔ ¬1≤h.val := by omega
    have G2 : ((h.val:Int)-2<0) ↔ ¬2≤h.val := by omega
    simp only [bracketPoly,Polynomial.coeff_add,Polynomial.coeff_C_mul,Polynomial.coeff_divX,
      Polynomial.coeff_C,coeff_X_mul_shift,Z1,Z2,ite_false,
      Int.sub_zero,Int.toNat_natCast,
      S1,S2,prefixVector_coeff_all (d:=12) (by decide),Bool.and_eq_true,decide_eq_true_eq,hc,
      G1,G2,ite_not,mul_ite,mul_zero]
    have NN : ¬(h.val:Int)<0 := by omega
    have H2 : (1≤h.val-1) ↔ 2≤h.val := by omega
    have E2 : h.val-1-1=h.val-2 := by omega
    simp only [NN,ite_false,H2,E2]
    by_cases h0 : h.val=0 <;> by_cases hk : k=4096 <;>
      by_cases h1 : 1≤h.val <;> by_cases h2 : 2≤h.val <;>
      simp only [h0,hk,h1,h2,ite_true,ite_false,and_true,and_false,add_zero] <;> omega


theorem rowLinear_bracket (s : System) (f : Weight) (k : ℕ)
    (x : Fin s.nvar → ℚ) (L : Fin s.groups → Fin 16 → ℚ) :
    rowLinear s (bracket s f k) x L =
      (scale:ℚ)*∑ g : Fin s.groups, ∑ h : Fin 15,
        ((bracketPoly f g.val k).coeff h.val : ℚ)*L g h.castSucc := by
  simp only [rowLinear,bracket_get_ordinary,Int.cast_zero,zero_mul,Finset.sum_const_zero,zero_add]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro g hg
  rw [Fin.sum_univ_castSucc,Finset.mul_sum]
  have Z := bracket_get_moment s f k g (Fin.last 15)
  simp only [show (Fin.last 15).val=15 by rfl,ite_true] at Z ⊢
  rw [Z,Int.cast_zero,zero_mul,add_zero]
  apply Finset.sum_congr rfl
  intro h hh
  have H : h.val≠15 := Nat.ne_of_lt h.isLt
  have E := bracket_get_moment s f k g h.castSucc
  simp only [Fin.val_castSucc,H,ite_false] at E
  simp only [Fin.val_castSucc,E,Int.cast_mul,mul_assoc]

#print axioms bracket_get_moment
#print axioms rowLinear_bracket

end HTTrees.Section8
