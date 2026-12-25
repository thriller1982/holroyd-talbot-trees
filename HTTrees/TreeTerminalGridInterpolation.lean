module

public import HTTrees.TreeTerminalBinomialRatio

@[expose] public section

namespace HTTrees.Exterior

open ForestAnalytic PowerSeries
open scoped PowerSeries

def matchingGridFactor (l : ℚ) (i : ℕ) : ℚ :=
  l-(i:ℚ)*(1-l)^2/(62-(i:ℚ))

theorem matching_grid_factor_nonneg {l : ℚ} (hl : (1/5:ℚ)≤l) (hl' : l≤1/2)
    {i : ℕ} (hi : i≤5) : 0≤matchingGridFactor l i := by
  have I : (i:ℚ)≤5 := by exact_mod_cast hi
  have U : (1-l)^2≤(4/5:ℚ)^2 := by
    nlinarith only [mul_nonneg (show 0≤l-1/5 by linarith) (show 0≤(4/5)+(1-l) by linarith)]
  have B : (i:ℚ)*(1-l)^2≤5*(4/5:ℚ)^2 := mul_le_mul I U (sq_nonneg _) (by norm_num)
  have D : (i:ℚ)*(1-l)^2/(62-i)≤1/5 := (div_le_iff₀ (by linarith)).mpr (by linarith only [B,I])
  unfold matchingGridFactor
  linarith only [D,hl]

theorem matching_falling_factor_cell (K B : ℕ) (hb : 62≤B) {l : ℚ}
    (hl : (1/5:ℚ)≤l) (hL : l≤(K:ℚ)/(K+B:ℕ)) (hx : (K:ℚ)/(K+B:ℕ)≤1/2)
    {i : ℕ} (hi : i≤5) :
    matchingGridFactor l i≤((K-i:ℕ):ℚ)/((K+B-i:ℕ):ℚ) := by
  let N := (K+B:ℕ)
  let x := (K:ℚ)/N
  have Bq : (62:ℚ)≤B := by exact_mod_cast hb
  have I : (i:ℚ)≤5 := by exact_mod_cast hi
  have Np : (0:ℚ)<N := by dsimp [N]; positivity
  have L1 : 0≤1-l := by linarith only [hL,hx]
  have KN : (K:ℚ)≥(1/5:ℚ)*(N:ℚ) := (le_div_iff₀ Np).mp (hl.trans hL)
  have ki : i≤K := by
    have H : ((i:ℚ))≤K := by dsimp [N] at KN; push_cast at KN; linarith only [KN,Bq,I,show (0:ℚ)≤K by positivity]
    exact_mod_cast H
  have ni : i≤N := ki.trans (by dsimp [N]; omega)
  have ip : 0<(N:ℚ)-i := by dsimp [N]; push_cast; linarith only [Bq,I,show (0:ℚ)≤K by positivity]
  have V : (N:ℚ)*(1-x)=B := by dsimp [x,N]; push_cast; field_simp [show (K:ℚ)+B≠0 by linarith only [Bq,show (0:ℚ)≤K by positivity]]; ring
  have A := mul_le_mul_of_nonneg_left (show 1-x≤1-l by linarith only [hL]) Np.le
  have Q : 62-(i:ℚ)≤((N:ℚ)-i)*(1-l) := by
    nlinarith only [V,A,Bq,mul_nonneg (show (0 : ℚ) ≤ (i : ℚ) by positivity) (show 0 ≤ l by linarith only [hl])]
  have M : (1-l)/((N:ℚ)-i)≤(1-l)^2/(62-i) := by
    apply (div_le_div_iff₀ ip (by linarith)).mpr
    nlinarith only [mul_le_mul_of_nonneg_left Q L1]
  have M' := (div_le_div_of_nonneg_right (show 1-x≤1-l by linarith only [hL]) ip.le).trans M
  have E := mul_le_mul_of_nonneg_left M' (show (0 : ℚ) ≤ (i : ℚ) by positivity)
  have Frac : ((K:ℚ)-i)/((N:ℚ)-i)=x-(i:ℚ)*((1-x)/((N:ℚ)-i)) := by
    dsimp only [x]
    field_simp [Np.ne',ip.ne']
    ring
  change matchingGridFactor l i≤((K-i:ℕ):ℚ)/((N-i:ℕ):ℚ)
  rw [Nat.cast_sub ki,Nat.cast_sub ni,Frac]
  unfold matchingGridFactor
  rw [mul_div_assoc]
  exact sub_le_sub hL E

def matchingGridProduct (l : ℚ) (j : ℕ) : ℚ := ∏ i∈Finset.range j,matchingGridFactor l i

theorem matching_falling_product_cell (K B : ℕ) (hb : 62≤B) {l : ℚ}
    (hl : (1/5:ℚ)≤l) (hL : l≤(K:ℚ)/(K+B:ℕ)) (hx : (K:ℚ)/(K+B:ℕ)≤1/2)
    {j : ℕ} (hj : j≤6) :
    matchingGridProduct l j≤matchingFalling K B j := by
  unfold matchingGridProduct matchingFalling
  apply Finset.prod_le_prod₀
  · intro i hi
    have h := Finset.mem_range.mp hi
    exact matching_grid_factor_nonneg hl (hL.trans hx) (by omega)
  · intro i hi
    have h := Finset.mem_range.mp hi
    exact matching_falling_factor_cell K B hb hl hL hx (by omega)

theorem matching_grid_product_nonneg {l : ℚ} (hl : (1/5:ℚ)≤l) (hl' : l≤1/2)
    {j : ℕ} (hj : j≤6) : 0≤matchingGridProduct l j := by
  apply Finset.prod_nonneg
  intro i hi
  have h := Finset.mem_range.mp hi
  exact matching_grid_factor_nonneg hl hl' (by omega)

def matchingGridSum (k : ℕ) (l : ℚ) : ℚ :=
  ∑ j∈Finset.range k,(k.choose (j+1):ℚ)*matchingGridProduct l (j+1)

theorem matching_grid_sum_eq {k : ℕ} (hk : k=5∨k=6) (l : ℚ) :
    matchingGridSum k l=matchingTerminalLower k l := by
  rcases hk with rfl|rfl <;>
    norm_num [matchingGridSum,matchingGridProduct,matchingGridFactor,matchingTerminalLower,
      Finset.sum_range_succ,Finset.prod_range_succ,List.range_succ,List.foldl_append,Nat.choose] <;> ring

#print axioms matching_falling_factor_cell
#print axioms matching_grid_sum_eq

end HTTrees.Exterior
