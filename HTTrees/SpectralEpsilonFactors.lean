module

public import HTTrees.SpectralSmallSTail

@[expose] public section

namespace HTTrees

open scoped BigOperators

def epsilonA (q e : ℚ) (j : ℕ) : ℚ :=
  let r := min j 6
  max 0 ((q-(r:ℚ)*e)/(1-(r:ℚ)*e))

def epsilonB (q e f : ℚ) (j : ℕ) : ℚ :=
  let r := min j 6
  max 0 (max ((q+(1-(r:ℚ))*e)/(1-((r:ℚ)+1)*e))
             ((q+(1-(r:ℚ))*f)/(1-((r:ℚ)+1)*f)))

theorem falling_factor_antitone {n m a b : ℕ} (hnm : n ≤ m) (ha : a ≤ b) (hbn : b ≤ n) (hbm : b<m) :
    ((n-b:ℕ):ℚ)/(m-b:ℕ)  ≤  ((n-a:ℕ):ℚ)/(m-a:ℕ) := by
  have P : (0:ℚ)<((m-b:ℕ):ℚ) := by exact_mod_cast (show 0<m-b by omega)
  have Q : (0:ℚ)<((m-a:ℕ):ℚ) := by exact_mod_cast (show 0<m-a by omega)
  apply (div_le_div_iff₀ P Q).mpr
  rw [Nat.cast_sub hbn,Nat.cast_sub (by omega : a ≤ m),Nat.cast_sub (by omega : a ≤ n),
    Nat.cast_sub hbm.le]
  have E : (n:ℚ) ≤ m := by exact_mod_cast hnm
  have F : (a:ℚ) ≤ b := by exact_mod_cast ha
  nlinarith only [mul_nonneg (sub_nonneg.mpr E) (sub_nonneg.mpr F)]

theorem epsilonA_upper {s k j : ℕ} (hs : 61 ≤ s) (hk : k+1<s) (hj : j<k)
    {q e : ℚ} (hq : (k:ℚ)/s ≤ q) (hq1 : q ≤ 1) (he0 : 0 ≤ e) (he : e ≤ 1/(s:ℚ)) :
    ((k-j:ℕ):ℚ)/(s-j:ℕ) ≤ epsilonA q e j := by
  let r := min j 6
  have R : r ≤ j := min_le_left _ _
  have E := falling_factor_antitone (show k ≤ s by omega) R (show j ≤ k by omega) (show j<s by omega)
  apply E.trans
  have P : (0:ℚ)<s := by exact_mod_cast (show 0<s by omega)
  have S : (61:ℚ) ≤ s := by exact_mod_cast hs
  have hR : (r:ℚ) ≤ 6 := by exact_mod_cast (min_le_right j 6)
  have R0 : (0:ℚ) ≤ r := by positivity
  have rP : 0<1-(r:ℚ)/(s:ℚ) := by rw [sub_pos,div_lt_iff₀ P]; linarith
  have eP : 0<1-(r:ℚ)*e := by
    have H := mul_le_mul_of_nonneg_left he R0
    rw [mul_one_div] at H
    linarith
  have ratio : ((k-r:ℕ):ℚ)/(s-r:ℕ)=((k:ℚ)/s-(r:ℚ)/s)/(1-(r:ℚ)/s) := by
    rw [Nat.cast_sub (by omega : r ≤ k),Nat.cast_sub (by omega : r ≤ s)]
    field_simp [P.ne',rP.ne']
  rw [ratio]
  change ((k:ℚ)/s-(r:ℚ)/s)/(1-(r:ℚ)/s) ≤ max 0 ((q-(r:ℚ)*e)/(1-(r:ℚ)*e))
  apply le_trans _ (le_max_right _ _)
  have Sub : (r:ℚ)*e ≤ (r:ℚ)/s := by rw [←mul_one_div]; exact mul_le_mul_of_nonneg_left he R0
  calc
    _  ≤  (q-(r:ℚ)/s)/(1-(r:ℚ)/s) :=
      (div_le_div_iff_of_pos_right rP).mpr (sub_le_sub_right hq _)
    _  ≤  _ := by
      apply (div_le_div_iff₀ rP eP).mpr
      nlinarith only [mul_nonneg (sub_nonneg.mpr hq1) (sub_nonneg.mpr Sub)]

theorem epsilon_fraction_endpoints {a b d x e f : ℚ} (hxe : e ≤ x) (hxf : x ≤ f)
    (he : 0<1-d*e) (hf : 0<1-d*f) (hx : 0<1-d*x) :
    (a+b*x)/(1-d*x) ≤ max ((a+b*e)/(1-d*e)) ((a+b*f)/(1-d*f)) := by
  by_cases h : 0 ≤ b+d*a
  · apply le_trans _ (le_max_right _ _)
    apply (div_le_div_iff₀ hx hf).mpr
    nlinarith only [mul_nonneg (sub_nonneg.mpr hxf) h]
  · apply le_trans _ (le_max_left _ _)
    apply (div_le_div_iff₀ hx he).mpr
    nlinarith only [mul_nonneg (sub_nonneg.mpr hxe) (show 0 ≤ -(b+d*a) by linarith)]

theorem epsilonB_upper {s k j : ℕ} (hs : 61 ≤ s) (hk : k+1<s) (hj : j<k)
    {q e f : ℚ} (hq : (k:ℚ)/s ≤ q) (he : e ≤ 1/(s:ℚ)) (hf : 1/(s:ℚ) ≤ f) (hf1 : f ≤ 1/61) :
    ((k+1-j:ℕ):ℚ)/(s-1-j:ℕ) ≤ epsilonB q e f j := by
  let r := min j 6
  have R : r ≤ j := min_le_left _ _
  have E := falling_factor_antitone (show k+1 ≤ s-1 by omega) R (show j ≤ k+1 by omega)
    (show j<s-1 by omega)
  apply E.trans
  have P : (0:ℚ)<s := by exact_mod_cast (show 0<s by omega)
  have hR : (r:ℚ)+1 ≤ 7 := by
    have H : (r:ℚ) ≤ 6 := by exact_mod_cast (min_le_right j 6)
    linarith
  have R0 : 0 ≤ (r:ℚ)+1 := by positivity
  have H (v : ℚ) (hv : v ≤ 1/61) : 0<1-((r:ℚ)+1)*v := by
    have T := mul_le_mul_of_nonneg_left hv R0
    linarith
  have ep := H e (he.trans (hf.trans hf1))
  have fp := H f hf1
  have rp := H (1/(s:ℚ)) (hf.trans hf1)
  have ratio : ((k+1-r:ℕ):ℚ)/(s-1-r:ℕ)=
      ((k:ℚ)/s+(1-(r:ℚ))*(1/(s:ℚ)))/(1-((r:ℚ)+1)*(1/(s:ℚ))) := by
    rw [Nat.cast_sub (by omega : r ≤ k+1),Nat.cast_add,Nat.cast_one,
      Nat.cast_sub (by omega : r ≤ s-1),Nat.cast_sub (by omega : 1 ≤ s),Nat.cast_one]
    field_simp [P.ne',rp.ne']
    <;> ring
  rw [ratio]
  change _  ≤  max 0 (max ((q+(1-(r:ℚ))*e)/(1-((r:ℚ)+1)*e))
                    ((q+(1-(r:ℚ))*f)/(1-((r:ℚ)+1)*f)))
  refine ((div_le_div_iff_of_pos_right rp).mpr (add_le_add hq le_rfl)).trans ?_
  exact (epsilon_fraction_endpoints he hf ep fp rp).trans (le_max_right _ _)

#print axioms epsilonA_upper
#print axioms epsilonB_upper
end HTTrees
