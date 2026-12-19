module

public import HTTrees.TreeLowIndependentCounts
public import HTTrees.SmallRankNormalizationScalar
public import HTTrees.ForestMiddleMomentFinal
public import Mathlib.Data.Nat.Choose.Cast
public import Mathlib.Algebra.BigOperators.NatAntidiagonal

@[expose] public section

namespace HTTrees.Exterior

open PowerSeries ForestAnalytic
open scoped PowerSeries

variable {V : Type*} [LinearOrder V]

theorem coeff_independenceSeries_X_rat (G : SimpleGraph V) (D : Finset V) (k : ℕ) :
    coeff k (independenceSeries G D (X : ℚ⟦X⟧))=((degreeFaces G D k).card : ℚ) := by
  classical
  unfold independenceSeries
  simp only [map_sum,coeff_X_pow]
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_one]
  have E : ((independentFaces G D).filter (fun s => k=s.card))=degreeFaces G D k := by
    ext s
    rw [Finset.mem_filter,mem_independentFaces,mem_degreeFaces]
    grind
  rw [E]

private theorem coeff_mul_range (k : ℕ) (H F : ℚ⟦X⟧) :
    coeff k (H*F)=∑ j∈Finset.range (k+1),coeff j H*coeff (k-j) F := by
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

theorem rankFour_P_raw (G : SimpleGraph V) (D : Finset V) :
    momentL G D 4 X=((degreeFaces G D 3).card : ℚ)-((degreeFaces G D 2).card : ℚ)+D.card-1 := by
  change coeff 4 (independenceSeries G D X*momentSubst X)=_
  rw [momentSubst_X,ForestAnalytic.toZ,mul_left_comm,coeff_succ_X_mul,coeff_mul_range]
  simp only [Finset.sum_range_succ,Finset.sum_range_zero, zero_add,coeff_independenceSeries_X_rat,
    degreeFaces_zero_card,degreeFaces_one_card,geom,coeff_mk]
  norm_num
  ring

theorem rankFour_Pa_raw (G : SimpleGraph V) (D : Finset V) :
    momentL G D 4 (X*X)=((degreeFaces G D 2).card : ℚ)-2*D.card+3 := by
  change coeff 4 (independenceSeries G D X*momentSubst (X*X))=_
  rw [show momentSubst (X*X) = momentSubst X*momentSubst X from map_mul momentSubst X X,
    momentSubst_X,ForestAnalytic.toZ,
    show independenceSeries G D (X : ℚ⟦X⟧)*(X*geom (-1)*(X*geom (-1))) =
      X*(X*(independenceSeries G D X*(geom (-1)*geom (-1)))) by ring,
    coeff_succ_X_mul,coeff_succ_X_mul,coeff_mul_range]
  have C₀ : coeff 0 (geom (-1)*geom (-1))=1 := by norm_num [coeff_mul_range,geom]
  have C₁ : coeff 1 (geom (-1)*geom (-1)) = -2 := by norm_num [coeff_mul_range,Finset.sum_range_succ,geom]
  have C₂ : coeff 2 (geom (-1)*geom (-1))=3 := by norm_num [coeff_mul_range,Finset.sum_range_succ,geom]
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,coeff_independenceSeries_X_rat,
    degreeFaces_zero_card,degreeFaces_one_card]
  norm_num
  have D₀ : constantCoeff (geom (-1))=1 := by rw [← coeff_zero_eq_constantCoeff]; simp [geom]
  rw [D₀,C₁,C₂]
  ring

theorem rat_choose_three {n : ℕ} (hn : 2≤n) :
    (n.choose 3 : ℚ)=(n : ℚ)*((n : ℚ)-1)*((n : ℚ)-2)/6 := by
  have E := Nat.descFactorial_eq_factorial_mul_choose n 3
  rw [Nat.descFactorial_succ n 2,Nat.descFactorial_succ n 1,Nat.descFactorial_succ n 0] at E
  have Q : (((n-2 : ℕ) : ℚ))*((n-1 : ℕ) : ℚ)*n=6*(n.choose 3 : ℚ) := by
    have H := congrArg (fun t : ℕ => (t : ℚ)) E
    push_cast at H
    norm_num [Nat.descFactorial,Nat.factorial] at H
    linarith only [H]
  rw [Nat.cast_sub hn,Nat.cast_sub (by omega : 1≤n)] at Q
  push_cast at Q
  linarith only [Q]

theorem tree_rankFour_normalization {V : Type*} [LinearOrder V] [Fintype V] {G : SimpleGraph V}
    (hG : G.IsTree) (hn : 16≤Fintype.card V) :
    let P := momentL G Finset.univ 4 X
    let t := momentL G Finset.univ 4 (X*X)/P
    274*((Fintype.card V : ℚ)-4)/12≤P ∧ 0<P ∧ t≤76/274 := by
  classical
  let n := Fintype.card V
  let N : ℚ := n
  let P := momentL G Finset.univ 4 X
  let Pa := momentL G Finset.univ 4 (X*X)
  have N0 : (16:ℚ)≤N := by dsimp [N,n]; exact_mod_cast hn
  have R₂ : ((degreeFaces G Finset.univ 2).card : ℚ)+(N-1)=N*(N-1)/2 := by
    have K := degreeFaces_two_add_edges G
    have eq : G.edgeFinset.card=Fintype.card V-1 := by have H := hG.card_edgeFinset; omega
    rw [eq] at K
    have Q := congrArg (fun x : ℕ => (x : ℚ)) K
    push_cast at Q
    rw [Nat.cast_sub (show 1≤Fintype.card V by omega),Nat.cast_one,Nat.cast_choose_two ℚ] at Q
    exact Q
  have R₃ := forest_degreeFaces_ge_path hG.isAcyclic Finset.univ 3
  rw [Finset.card_univ,show Fintype.card V+1-3=n-2 by omega] at R₃
  have R' : ((n-2 : ℕ).choose 3 : ℚ)≤((degreeFaces G Finset.univ 3).card : ℚ) := by exact_mod_cast R₃
  rw [rat_choose_three (by omega),Nat.cast_sub (by omega)] at R'
  have P₀ := rankFour_P_raw G Finset.univ
  rw [Finset.card_univ] at P₀
  change P = _ at P₀
  have Pa₀ := rankFour_Pa_raw G Finset.univ
  rw [Finset.card_univ] at Pa₀
  change Pa = _ at Pa₀
  have B : (N-1)*(N-2)*(N-3)/6-(N-1)*(N-3)+N-2≤P := by
    change (N-2)*(N-2-1)*(N-2-2)/6≤_ at R'
    change P=((degreeFaces G Finset.univ 3).card : ℚ)-((degreeFaces G Finset.univ 2).card : ℚ)+N-1 at P₀
    linarith only [R₂,R',P₀]
  exact smallRank_four_scalar N0 B (by linarith only [Pa₀,R₂])

#print axioms tree_rankFour_normalization

end HTTrees.Exterior
