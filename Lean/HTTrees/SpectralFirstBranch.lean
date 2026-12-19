module

public import HTTrees.SpectralFalling
public import Mathlib.Tactic.NormNum

@[expose] public section

namespace HTTrees

def spectralC (k s : ℕ) : ℚ := 1-((k:ℚ)/s)^3*(1-1/(2*(k:ℚ))-1/(2*((s:ℚ)-1)))

def spectralHarmonicIndex (k s i : ℕ) : ℚ :=
  (i:ℚ)*((s:ℚ)+k-i+1)/((s:ℚ)+k)

def spectralDir (k s i : ℕ) : ℚ := fallingRatio k s i ^ 2

def spectralRect (k s i : ℕ) : ℚ := fallingRatio k s i * fallingRatio (k+1) (s-1) i

/-- Rational form of the inverse square-root tangent bound. -/
theorem inverse_sqrt_tangent_sq {x : ℚ} (_h0 : 0≤x) (h1 : x≤1) :
    (1-x/2)^2*(1+x)≤1 := by
  nlinarith only [mul_nonneg (sq_nonneg x) (show 0≤3-x by linarith)]

theorem spectral_tangent_product {x y : ℚ} (hx : 0≤x) (hx' : x≤1) (hy : 0≤y) (hy' : y≤1) :
    (1-x/2-y/2)^2*((1+x)*(1+y))≤1 := by
  have E : (1-x/2-y/2)^2≤((1-x/2)*(1-y/2))^2 := by
    have H : 1-x/2-y/2≤(1-x/2)*(1-y/2) := by nlinarith only [mul_nonneg hx hy]
    exact pow_le_pow_left₀ (by linarith) H 2
  calc
    _ ≤ ((1-x/2)*(1-y/2))^2*((1+x)*(1+y)) :=
      mul_le_mul_of_nonneg_right E (mul_nonneg (by linarith) (by linarith))
    _ = ((1-x/2)^2*(1+x))*((1-y/2)^2*(1+y)) := by ring
    _ ≤ 1*1 := mul_le_mul (inverse_sqrt_tangent_sq hx hx') (inverse_sqrt_tangent_sq hy hy')
      (mul_nonneg (sq_nonneg _) (by linarith)) (by norm_num)
    _ = 1 := by norm_num

/-- G3's degree-one squared singular factors obey the simultaneous bound
at every non-endpoint projection. -/
theorem spectral_first_mode {k s : ℕ} (hk : 1≤k) (hs : k<s) :
    spectralDir k s 1+(17/4)*spectralRect k s 1*(1-spectralC k s)^2
      ≤ ((k:ℚ)/s)^2+(17/4)*((k:ℚ)/s)^8 := by
  have K : (1:ℚ)≤k := by exact_mod_cast hk
  have S : (2:ℚ)≤s := by exact_mod_cast (show 2≤s by omega)
  have kp : (0:ℚ)<k := by linarith
  have sp : (0:ℚ)<s := by linarith
  have sm : (0:ℚ)<(s:ℚ)-1 := by linarith
  have hs' : 1≤s := by omega
  have H := spectral_tangent_product (x:=1/(k:ℚ)) (y:=1/((s:ℚ)-1))
    (by positivity) ((div_le_iff₀ kp).mpr (by simpa using K))
    (by positivity) ((div_le_iff₀ sm).mpr (by linarith))
  have C : 1-spectralC k s =
      ((k:ℚ)/s)^3*(1-(1/(k:ℚ))/2-(1/((s:ℚ)-1))/2) := by
    unfold spectralC
    field_simp
    ring
  have D : ∀ a b, fallingRatio a b 1 = (a:ℚ)/b := by
    simp [fallingRatio]
  have E : (k:ℚ)/s*((k:ℚ)+1)/((s:ℚ)-1) =
      ((k:ℚ)/s)^2*((1+1/(k:ℚ))*(1+1/((s:ℚ)-1))) := by
    field_simp
    ring
  unfold spectralDir spectralRect
  rw [D k s,D (k+1) (s-1),Nat.cast_add,Nat.cast_one,Nat.cast_sub hs',Nat.cast_one,C]
  have Rp : (k:ℚ)/s*(((k:ℚ)+1)/((s:ℚ)-1)) =
      ((k:ℚ)/s)^2*((1+1/(k:ℚ))*(1+1/((s:ℚ)-1))) := by
    rw [← mul_div_assoc]
    exact E
  rw [Rp]
  calc
    _ = ((k:ℚ)/s)^2+(17/4)*((k:ℚ)/s)^8 *
        ((1-(1/(k:ℚ))/2-(1/((s:ℚ)-1))/2)^2*((1+1/(k:ℚ))*(1+1/((s:ℚ)-1)))) := by ring
    _ ≤ ((k:ℚ)/s)^2+(17/4)*((k:ℚ)/s)^8*1 :=
      add_le_add_right (mul_le_mul_of_nonneg_left H (by positivity)) _
    _ = _ := by ring

#print axioms spectral_first_mode

end HTTrees
