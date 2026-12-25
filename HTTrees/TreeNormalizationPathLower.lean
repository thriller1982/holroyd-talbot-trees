module

public import HTTrees.TreeSmallNormalization

@[expose] public section

namespace HTTrees.Exterior

open PowerSeries ForestAnalytic
open scoped PowerSeries

private theorem path_half_binom {r i : ℕ} (hr : 0<r) (hi : i<r) :
    (1/2 : ℚ)*((2*r-i).choose (r-1-i) : ℚ)≤((2*r-1-i).choose (r-1-i) : ℚ) := by
  let k := r-1-i
  let b := 2*r-1-i
  have E := Nat.choose_mul_succ_eq b k
  have K : b+1=2*r-i := by dsimp [b]; omega
  have L : b+1-k=r+1 := by dsimp [b,k]; omega
  rw [L] at E
  have Q := congrArg (fun x : ℕ => (x : ℚ)) E
  push_cast at Q
  have W : ((b : ℚ)+1)≤2*((r : ℚ)+1) := by
    have H : b+1≤2*(r+1) := by dsimp [b]; omega
    exact_mod_cast H
  have M := mul_le_mul_of_nonneg_left W (show (0:ℚ)≤(b.choose k : ℚ) by positivity)
  have D : (0:ℚ)<(r : ℚ)+1 := by positivity
  change (1/2 : ℚ)*((2*r-i).choose k : ℚ)≤(b.choose k : ℚ)
  rw [← K]
  apply (mul_le_mul_iff_left₀ D).mp
  linarith only [M,Q]

theorem forest_normalization_ge_half_path {V : Type*} [LinearOrder V] {G : SimpleGraph V}
    (hG : G.IsAcyclic) {D : Finset V} {r : ℕ} (hr : 0<r)
    (hm : IsAdmissible G D (2*(r : ℤ))) :
    (1/2 : ℚ)*((D.card+1-(r-1)).choose (r-1) : ℚ)≤momentL G D r X := by
  let H := forestH G D (2*(r : ℤ))
  have C : CoeffNN H := coeffNN_forestH hG hm
  have W := phi_X_mul (r-1) (2*r-1) H
  rw [show r-1+1=r by omega,show 2*r-1+1=2*r by omega] at W
  rw [momentL_eq_phi,W]
  have F : phi (r-1) (2*r) H=((degreeFaces G D (r-1)).card : ℚ) := by
    have hcast : ((2*r : ℕ) : ℤ)=2*(r : ℤ) := by omega
    change phi (r-1) (2*r) (forestH G D (2*(r : ℤ)))=_
    rw [← hcast,← mul_one (forestH G D (↑(2*r))),forest_phi_actual_coeff G D (by omega),map_one,mul_one]
    exact coeff_independenceSeries_X_rat _ _ _
  have P₀ : (1/2 : ℚ)*phi (r-1) (2*r) H≤phi (r-1) (2*r-1) H := by
    unfold phi
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    have hi' := Finset.mem_range.mp hi
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (path_half_binom hr (by omega)) (C i)
  apply le_trans _ P₀
  rw [F]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast forest_degreeFaces_ge_path hG D (r-1)) (by norm_num)

#print axioms forest_normalization_ge_half_path

end HTTrees.Exterior
