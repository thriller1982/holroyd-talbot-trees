module

public import HTTrees.SpectralDualSigns

@[expose] public section

namespace HTTrees.ForestAnalytic

theorem spectralDualW_previous {r j : ℕ} (hj : 0<j) (hjr : j ≤ r) (F : ℚ→ℚ) :
    spectralDualW r F (j-1)=spectralMomentCount r j*
      F (spectralMomentU r j+1/(r:ℚ)) := by
  have P : (0:ℚ)<r := by exact_mod_cast (show 0<r by omega)
  unfold spectralDualW
  rw [spectral_moment_ct (by omega : j-1<r),spectralMomentCount,
    show 2*r-1-(j-1)=2*r-j by omega,show r-1-(j-1)=r-j by omega]
  congr 2
  unfold spectralMomentU
  rw [←add_div]
  congr 1
  exact_mod_cast (show r-(j-1)=r-j+1 by omega)

theorem spectralDualW_next {r j : ℕ} (hr : 2 ≤ r) (hj : j ≤ r) (F : ℚ→ℚ) :
    spectralDualW r F (j+1)=spectralMomentCount r j*spectralMomentZ r j*
      F (spectralMomentU r j-1/(r:ℚ)) := by
  by_cases h : j+1<r
  · rw [spectralDualW,spectral_moment_ct h,spectral_moment_cz h,
      show 2*r-1-(j+1)=2*r-2-j by omega,show r-1-(j+1)=r-2-j by omega]
    congr 2
    unfold spectralMomentU
    rw [←sub_div]
    exact congrArg (·/(r:ℚ)) (by
      push_cast [Nat.cast_sub (show j+1 ≤ r by omega),Nat.cast_sub (show j ≤ r by omega)]
      ring)
  · rw [spectralDualW_zero r F (by omega : r ≤ j+1)]
    by_cases hjr : j=r
    · subst j
      simp [spectralMomentZ,spectralMomentT,spectralMomentU]
    · have E : r-j=1 := by omega
      unfold spectralMomentZ spectralMomentU
      rw [E,Nat.cast_one,sub_self,zero_div,mul_zero,mul_zero,zero_mul]

def spectralDplus (eta u v : ℚ) (F : ℚ→ℚ) : ℚ :=
  let t := u/(1+u)
  let z := t*((u-v)/(1+u-v))
  (u-1)*F (u+v)+(eta-1+3*u)*t*F u+(1-u)*z*F (u-v)/3

def spectralDminus (eta u v : ℚ) (F : ℚ→ℚ) : ℚ :=
  let t := u/(1+u)
  let z := t*((u-v)/(1+u-v))
  (1-u)*F (u+v)-(2+eta)*t*F u+(1-4*eta+u)*z*F (u-v)

theorem spectralDplus_transpose {r j : ℕ} (hr : 2 ≤ r) (hj : j ≤ r) (eta : ℚ) (F : ℚ→ℚ) :
    let w := spectralDualW r F;
    -((j:ℚ)*w (j-1)+(3*(j:ℚ)-(2+eta)*r)*w j-(j:ℚ)/3*w (j+1)) =
      (r:ℚ)*spectralMomentCount r j*spectralDplus eta (spectralMomentU r j) (1/(r:ℚ)) F := by
  intro w
  let u := spectralMomentU r j
  let t := spectralMomentT r j
  let z := spectralMomentZ r j
  let C := spectralMomentCount r j
  let v : ℚ := 1/(r:ℚ)
  have R : (r:ℚ)≠0 := by exact_mod_cast (show r≠0 by omega)
  have ru : (r:ℚ)*u=(r:ℚ)-j := by
    unfold u spectralMomentU
    rw [mul_comm,div_mul_cancel₀ _ R,Nat.cast_sub hj]
  have wp : (j:ℚ)*w (j-1)=(j:ℚ)*(C*F (u+v)) := by
    by_cases hz : j=0
    · simp [hz]
    · rw [show w (j-1)=C*F (u+v) from spectralDualW_previous (by omega) hj F]
  have wn : w (j+1)=C*z*F (u-v) := spectralDualW_next hr hj F
  have we : w j=C*t*F u := rfl
  have ER : (j:ℚ)=(r:ℚ)*(1-u) := by linarith
  have E₂ : (r:ℚ)*(eta-1+3*u)=(2+eta)*r-3*(j:ℚ) := by nlinarith only [ru]
  change -((j:ℚ)*w (j-1)+_-(j:ℚ)/3*w (j+1))=(r:ℚ)*C*spectralDplus eta u v F
  rw [wp,wn,we]
  change -((j:ℚ)*(C*F (u+v))+_-(j:ℚ)/3*(C*z*F (u-v)))=
    (r:ℚ)*C*((u-1)*F (u+v)+(eta-1+3*u)*t*F u+(1-u)*z*F (u-v)/3)
  calc
    _ = -(j:ℚ)*(C*F (u+v))+((2+eta)*r-3*(j:ℚ))*(C*t*F u)+(j:ℚ)/3*(C*z*F (u-v)) := by ring
    _ = _ := by rw [←E₂,ER]; ring

theorem spectralDminus_transpose {r j : ℕ} (hr : 2 ≤ r) (hj : j ≤ r) (eta : ℚ) (F : ℚ→ℚ) :
    let w := spectralDualW r F;
    -((2+eta)*r*w j-(j:ℚ)*w (j-1)+((4*eta-2)*r+(j:ℚ))*w (j+1)) =
      (r:ℚ)*spectralMomentCount r j*spectralDminus eta (spectralMomentU r j) (1/(r:ℚ)) F := by
  intro w
  let u := spectralMomentU r j
  let t := spectralMomentT r j
  let z := spectralMomentZ r j
  let C := spectralMomentCount r j
  let v : ℚ := 1/(r:ℚ)
  have R : (r:ℚ)≠0 := by exact_mod_cast (show r≠0 by omega)
  have ru : (r:ℚ)*u=(r:ℚ)-j := by
    unfold u spectralMomentU
    rw [mul_comm,div_mul_cancel₀ _ R,Nat.cast_sub hj]
  have wp : (j:ℚ)*w (j-1)=(j:ℚ)*(C*F (u+v)) := by
    by_cases hz : j=0
    · simp [hz]
    · rw [show w (j-1)=C*F (u+v) from spectralDualW_previous (by omega) hj F]
  have wn : w (j+1)=C*z*F (u-v) := spectralDualW_next hr hj F
  have we : w j=C*t*F u := rfl
  have ER : (j:ℚ)=(r:ℚ)*(1-u) := by linarith
  have E₂ : (r:ℚ)*(1-4*eta+u)= -((4*eta-2)*r+(j:ℚ)) := by nlinarith only [ru]
  change -(_-(j:ℚ)*w (j-1)+_)= (r:ℚ)*C*spectralDminus eta u v F
  rw [wp,wn,we]
  change -((2+eta)*r*(C*t*F u)-(j:ℚ)*(C*F (u+v))+((4*eta-2)*r+(j:ℚ))*(C*z*F (u-v)))=
    (r:ℚ)*C*((1-u)*F (u+v)-(2+eta)*t*F u+(1-4*eta+u)*z*F (u-v))
  calc
    _ = (j:ℚ)*(C*F (u+v))-(2+eta)*r*(C*t*F u)+(-((4*eta-2)*r+(j:ℚ)))*(C*z*F (u-v)) := by ring
    _ = _ := by rw [←E₂,ER]; ring

#print axioms spectralDminus_transpose
#print axioms spectralDplus_transpose
end HTTrees.ForestAnalytic
