module

public import HTTrees.TreeRankFourMoments
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

namespace HTTrees.Exterior

open PowerSeries ForestAnalytic
open scoped PowerSeries

variable {V : Type*} [LinearOrder V]

theorem coeff_one_sub_X_pow_rat (m j : ℕ) :
    coeff j ((1-X : ℚ⟦X⟧)^m)=(-1:ℚ)^j*(m.choose j : ℚ) := by
  rw [show (1-X : ℚ⟦X⟧)^m=((-X)+1)^m by rw [sub_eq_add_neg,add_comm 1],add_pow]
  have N : -(X : ℚ⟦X⟧)=(-1)*X := (neg_one_mul _).symm
  simp only [N,mul_pow,one_pow,mul_one,map_sum,mul_assoc]
  have F (i : ℕ) : (-1 : ℚ⟦X⟧)^i*(X^i*(m.choose i : ℚ⟦X⟧))=
      C ((-1:ℚ)^i*(m.choose i : ℚ))*X^i := by
    rw [map_mul,map_pow,map_neg,map_one,map_natCast]
    ring
  simp only [F,coeff_C_mul,coeff_X_pow,mul_ite,mul_one,mul_zero]
  by_cases h : j≤m
  · rw [Finset.sum_ite_eq,if_pos (Finset.mem_range.mpr (by omega))]
  · rw [Nat.choose_eq_zero_of_lt (by omega),Nat.cast_zero,mul_zero,
      Finset.sum_ite_eq,if_neg ((fun hJ => h (by have E := Finset.mem_range.mp hJ; omega)))]

theorem scaleAt_mul_ratio_pow (m : ℤ) (i : ℕ) :
    scaleAt m*ratio^i=X^i*scaleAt (m-(i : ℤ)) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ,← mul_assoc,ih,mul_assoc,scaleAt_mul_ratio,← mul_assoc,← pow_succ]
    congr 2
    omega

theorem forestH_coeff_binomial_low (G : SimpleGraph V) (D : Finset V) {m k : ℕ} (h : k≤m) :
    coeff k (forestH G D m)=
    ∑ i∈Finset.range (k+1), (degreeFaces G D i).card * ((-1 : ℚ)^(k-i)*((m-i).choose (k-i) : ℚ)) := by
  classical
  let N := max D.card k+1
  have HN : D.card<N := by dsimp [N]; omega
  rw [forestH,independenceSeries_degreeSum G D ratio N HN,Finset.mul_sum,map_sum]
  have F (i : ℕ) : scaleAt (m : ℤ)*((degreeFaces G D i).card • ratio^i)=
      (degreeFaces G D i).card • (X^i*scaleAt ((m : ℤ)-(i : ℤ))) := by
    simp only [nsmul_eq_mul]
    rw [mul_left_comm,scaleAt_mul_ratio_pow]
  simp only [F,map_nsmul]
  rw [← Finset.sum_subset (s₁:=Finset.range (k+1)) (Finset.range_subset_range.mpr (by dsimp [N]; omega))]
  · apply Finset.sum_congr rfl
    intro i hi
    have H := Finset.mem_range.mp hi
    rw [coeff_X_pow_mul',if_pos (by omega : i≤k)]
    rw [show (m : ℤ)-(i : ℤ)=((m-i : ℕ) : ℤ) by omega,scaleAt_nat,coeff_one_sub_X_pow_rat,nsmul_eq_mul]
  · intro i hi hi'
    have H : k < i := by simpa only [Finset.mem_range,not_lt, Nat.succ_le_iff] using hi'
    rw [coeff_X_pow_mul',if_neg (not_le_of_gt H),nsmul_zero]

theorem forestH_coeff_at_one (G : SimpleGraph V) (D : Finset V) {m : ℕ} (hm : 1≤m) :
    coeff 1 (forestH G D m)=(D.card : ℚ)-m := by
  rw [forestH_coeff_binomial_low G D hm]
  simp [Finset.sum_range_succ, degreeFaces_zero_card,degreeFaces_one_card]
  ring

theorem forestH_coeff_at_two (G : SimpleGraph V) (D : Finset V) {m : ℕ} (hm : 2≤m) :
    coeff 2 (forestH G D m)=((degreeFaces G D 2).card : ℚ)-((m : ℚ)-1)*D.card+(m.choose 2 : ℚ) := by
  rw [forestH_coeff_binomial_low G D hm]
  simp [Finset.sum_range_succ,degreeFaces_zero_card,degreeFaces_one_card,
    Nat.cast_sub (show 1≤m by omega)]
  ring

theorem forestH_coeff_at_three (G : SimpleGraph V) (D : Finset V) {m : ℕ} (hm : 3≤m) :
    coeff 3 (forestH G D m)=((degreeFaces G D 3).card : ℚ)-
      ((m : ℚ)-2)*(degreeFaces G D 2).card+((m-1 : ℕ).choose 2 : ℚ)*D.card-(m.choose 3 : ℚ) := by
  rw [forestH_coeff_binomial_low G D hm]
  simp [Finset.sum_range_succ,degreeFaces_zero_card,degreeFaces_one_card,
    Nat.cast_sub (show 2≤m by omega)]
  ring

theorem tree_coeff23_lower {V : Type*} [LinearOrder V] [Fintype V] {G : SimpleGraph V}
    (hG : G.IsTree) {r : ℕ} (hr : 4≤r) (hn : 4*r≤Fintype.card V) :
    let d := (Fintype.card V : ℚ)-4*r
    let H := forestH G Finset.univ (2*r : ℕ)
    coeff 2 H=c1TreeCoefTwoLower r d ∧ c1TreeCoefThreeLower r d≤coeff 3 H := by
  classical
  let n := Fintype.card V
  have nr : 16≤n := by omega
  have R₂ : ((degreeFaces G Finset.univ 2).card : ℚ)+(n-1 : ℕ)=
      (n : ℚ)*((n : ℚ)-1)/2 := by
    have H := degreeFaces_two_add_edges G
    have e : G.edgeFinset.card=n-1 := by have H := hG.card_edgeFinset; omega
    rw [e] at H
    exact_mod_cast (show (((degreeFaces G Finset.univ 2).card+ (n-1) : ℕ) : ℚ)=
      (n : ℚ)*((n : ℚ)-1)/2 by rw [H,Nat.cast_choose_two ℚ])
  rw [Nat.cast_sub (by omega : 1≤n),Nat.cast_one] at R₂
  have R₃ := forest_degreeFaces_ge_path hG.isAcyclic Finset.univ 3
  rw [Finset.card_univ,show Fintype.card V+1-3=n-2 by omega] at R₃
  have R' : ((n-2 : ℕ).choose 3 : ℚ)≤((degreeFaces G Finset.univ 3).card : ℚ) := by exact_mod_cast R₃
  rw [rat_choose_three (by omega),Nat.cast_sub (by omega)] at R'
  dsimp only
  constructor
  · rw [forestH_coeff_at_two G Finset.univ (m:=2*r) (by omega),Nat.cast_choose_two ℚ,Finset.card_univ]
    simp only [Nat.cast_mul,Nat.cast_ofNat,c1TreeCoefTwoLower]
    linarith only [R₂]
  · rw [forestH_coeff_at_three G Finset.univ (m:=2*r) (by omega),
      rat_choose_three (by omega : 2≤2*r),Nat.cast_choose_two ℚ,Finset.card_univ,
      Nat.cast_sub (by omega : 1≤2*r)]
    have E : (((degreeFaces G Finset.univ 2).card : ℚ))=(n : ℚ)*((n : ℚ)-1)/2-((n : ℚ)-1) :=
      eq_sub_of_add_eq R₂
    rw [E]
    simp only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
    change c1TreeCoefThreeLower (r : ℚ) ((n : ℚ)-4*r)≤_
    unfold c1TreeCoefThreeLower
    linarith only [R']

#print axioms tree_coeff23_lower

end HTTrees.Exterior
