module

public import HTTrees.SpectralForestWeights
public import HTTrees.SpectralMomentDomain

@[expose] public section

namespace HTTrees

open PowerSeries ForestAnalytic
open scoped BigOperators PowerSeries

def spectralMomentCount (r j : ℕ) : ℚ := (2*r-j).choose (r-j)
def spectralMomentU (r j : ℕ) : ℚ := ((r-j:ℕ):ℚ)/r
def spectralMomentT (r j : ℕ) : ℚ := spectralMomentU r j/(1+spectralMomentU r j)
def spectralMomentZ (r j : ℕ) : ℚ :=
  spectralMomentT r j*((spectralMomentU r j-1/(r:ℚ))/(1+spectralMomentU r j-1/(r:ℚ)))

theorem choose_times_fraction (n k : ℕ) (hn : 0<n) (hk : 0<k) :
    (n.choose k:ℚ)*(k:ℚ)/n=((n-1).choose (k-1):ℚ) := by
  have E := congrArg (fun x : ℕ=>(x:ℚ)) (Nat.add_one_mul_choose_eq (n-1) (k-1))
  rw [Nat.sub_add_cancel hn,Nat.sub_add_cancel hk,Nat.cast_mul,Nat.cast_mul] at E
  apply (div_eq_iff (by exact_mod_cast hn.ne' : (n:ℚ)≠0)).mpr
  linarith only [E,show ((n-1).choose (k-1):ℚ)*n=(n:ℚ)*((n-1).choose (k-1):ℚ) by ring]

theorem spectral_moment_ct {r j : ℕ} (h : j<r) :
    spectralMomentCount r j*spectralMomentT r j = ((2*r-1-j).choose (r-1-j):ℚ) := by
  have R : (0:ℚ)<r := by exact_mod_cast (show 0<r by omega)
  have J : ((r-j:ℕ):ℚ)=(r:ℚ)-j := by exact Nat.cast_sub h.le
  have E : spectralMomentT r j=((r-j:ℕ):ℚ)/(2*r-j:ℕ) := by
    unfold spectralMomentT spectralMomentU
    rw [J,Nat.cast_sub (by omega : j ≤ 2*r)]
    push_cast
    field_simp [R.ne']
    ring
  rw [E,spectralMomentCount,←mul_div_assoc,choose_times_fraction _ _ (by omega) (by omega)]
  rw [show 2*r-j-1=2*r-1-j by omega,show r-j-1=r-1-j by omega]

theorem spectral_moment_cz {r j : ℕ} (h : j+1<r) :
    spectralMomentCount r j*spectralMomentZ r j = ((2*r-2-j).choose (r-2-j):ℚ) := by
  have R : (0:ℚ)<r := by exact_mod_cast (show 0<r by omega)
  have J : ((r-j:ℕ):ℚ)=(r:ℚ)-j := by exact Nat.cast_sub (by omega)
  have E : (spectralMomentU r j-1/(r:ℚ))/(1+spectralMomentU r j-1/(r:ℚ)) =
      ((r-1-j:ℕ):ℚ)/(2*r-1-j:ℕ) := by
    unfold spectralMomentU
    rw [J,Nat.cast_sub (by omega : j ≤ 2*r-1),Nat.cast_sub (by omega : 1 ≤ 2*r),
      Nat.cast_sub (by omega : j ≤ r-1),Nat.cast_sub (by omega : 1 ≤ r)]
    push_cast
    field_simp [R.ne']
    ring
  rw [spectralMomentZ,←mul_assoc,spectral_moment_ct (by omega),E,←mul_div_assoc,
    choose_times_fraction _ _ (by omega) (by omega)]
  rw [show 2*r-1-j-1=2*r-2-j by omega,show r-1-j-1=r-2-j by omega]

theorem spectral_moment_c_diff {r j : ℕ} (hr : 2 ≤ r) (hj : j<r) :
    spectralMomentCount r j*(spectralMomentT r j-spectralMomentZ r j) =
      ((2*r-2-j).choose (r-1-j):ℚ) := by
  by_cases h : j+1<r
  · rw [mul_sub,spectral_moment_ct hj,spectral_moment_cz h,
      show 2*r-1-j=(2*r-2-j)+1 by omega,show r-1-j=(r-2-j)+1 by omega,
      Nat.choose_succ_succ,Nat.cast_add]; ring
  · have E : r-j=1 := by omega
    have Z : spectralMomentZ r j=0 := by
      unfold spectralMomentZ spectralMomentU
      rw [E,Nat.cast_one,sub_self,zero_div,mul_zero]
    rw [Z,sub_zero,spectral_moment_ct hj,show r-1-j=0 by omega,Nat.choose_zero_right,Nat.choose_zero_right]

theorem spectral_moment_phi_first (H : ℚ⟦X⟧) (r : ℕ) (hr : 0<r) :
    ∑ j∈Finset.range (r+1), coeff j H*spectralMomentCount r j*spectralMomentT r j =
      phi (r-1) (2*r-1) H := by
  rw [Finset.sum_range_succ]
  have z : spectralMomentT r r=0 := by simp [spectralMomentT,spectralMomentU]
  rw [z,mul_zero,add_zero,phi,Nat.sub_add_cancel hr]
  apply Finset.sum_congr rfl
  intro j hj
  rw [mul_assoc,spectral_moment_ct (Finset.mem_range.mp hj)]

theorem spectral_moment_phi_second (H : ℚ⟦X⟧) (r : ℕ) (hr : 2≤r) :
    ∑ j∈Finset.range (r+1), coeff j H*spectralMomentCount r j*spectralMomentZ r j =
      phi (r-2) (2*r-2) H := by
  rw [Finset.sum_range_succ]
  have z : spectralMomentZ r r=0 := by simp [spectralMomentZ,spectralMomentT,spectralMomentU]
  have z' : spectralMomentZ r (r-1)=0 := by
    have E : r-(r-1)=1 := by omega
    unfold spectralMomentZ spectralMomentU
    rw [E,Nat.cast_one,sub_self,zero_div,mul_zero]
  rw [z,mul_zero,add_zero]
  conv_lhs => arg 1; rw [show r=(r-1)+1 by omega]
  rw [Finset.sum_range_succ]
  rw [z',mul_zero,add_zero,phi,show r-2+1=r-1 by omega]
  apply Finset.sum_congr rfl
  intro j hj
  rw [mul_assoc,spectral_moment_cz (by have := Finset.mem_range.mp hj; omega)]

theorem spectral_moment_ratio_eq {r j : ℕ} (hr : 2≤r) (hj : j<r) :
    (spectralMomentU r j-1/(r:ℚ))/(1-1/(r:ℚ))=(((r-1-j:ℕ):ℚ)/((r-1:ℕ):ℚ)) := by
  have P : (0:ℚ)<r := by exact_mod_cast (show 0<r by omega)
  have P' : (0:ℚ)<(r:ℚ)-1 := by exact_mod_cast (show (0:ℤ)<(r:ℤ)-1 by omega)
  unfold spectralMomentU
  rw [Nat.cast_sub hj.le,Nat.cast_sub (by omega : j≤r-1),Nat.cast_sub (by omega : 1≤r),Nat.cast_one]
  field_simp [P.ne',P'.ne']
  ring

#print axioms spectral_moment_phi_first
#print axioms spectral_moment_phi_second
#print axioms spectral_moment_c_diff
end HTTrees
