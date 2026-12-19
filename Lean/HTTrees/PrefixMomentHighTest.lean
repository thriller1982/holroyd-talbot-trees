module

public import HTTrees.PrefixMomentHigh
public import HTTrees.ForestMomentCoefficientRule

@[expose] public section

namespace HTTrees.ForestAnalytic

open PowerSeries
open scoped PowerSeries

/-- The arithmetic test for III after the binomial denominators are
cleared. This lemma also handles the low-n cases once checked. -/
theorem prefix_phi_of_J_nonneg {a s i j : ℚ} (strong : Bool)
    {k K B : ℕ} (hn : 3 ≤ K+B) (hkB : (B : ℚ)+a+j=k)
    (hJ : 0 ≤ prefixJ strong a s i j ((K : ℚ)/((K+B : ℕ) : ℚ)) (K+B : ℕ)) :
    0 ≤ phi K (K+B) (momentCubic (fun l => (k : ℚ)*firstMoment_f l+prefixY strong a s i j l)) := by
  let n := K+B
  let p : ℚ := (K : ℚ)/n
  let Y := prefixY strong a s i j
  let W := fun l => (k : ℚ)*firstMoment_f l+Y l
  have hn0 : (0 : ℚ) < n := by exact_mod_cast (show 0 < n by omega)
  have Hcancel : (n : ℚ)*p = K := by
    dsimp [p]
    field_simp
  have Hn : (n : ℚ) = (K : ℚ)+B := by exact_mod_cast (show n = K+B from rfl)
  have he : (n : ℚ)*(1-p)+(a+j)=k := by
    linear_combination Hn - Hcancel + hkB
  have H := chooseMoment_clear (n:=n) (K:=K) hn firstMoment_f Y (a+j)
  dsimp only at H
  change ((n : ℚ)-1)*((n : ℚ)-2)*
      ((((n : ℚ)*(1-p)+(a+j))*firstMoment_f 0+Y 0)*chooseMoment n K 0 +
        (((n : ℚ)*(1-p)+(a+j))*firstMoment_f 1+Y 1)*chooseMoment n K 1 +
        (((n : ℚ)*(1-p)+(a+j))*firstMoment_f 2+Y 2)*chooseMoment n K 2 +
        (((n : ℚ)*(1-p)+(a+j))*firstMoment_f 3+Y 3)*chooseMoment n K 3) =
       chooseMoment n K 0 * prefixJ strong a s i j p n at H
  rw [he] at H
  change 0 ≤ phi K n (momentCubic W)
  rw [phi_momentCubic (Nat.le_add_right K B)]
  have hn' : (2 : ℚ) < n := by exact_mod_cast (show 2<n by omega)
  apply nonneg_of_mul_nonneg_right (a:=((n : ℚ)-1)*((n : ℚ)-2)) _ (mul_pos (by linarith) (sub_pos.mpr hn'))
  dsimp only [W]
  rw [H]
  exact mul_nonneg (by rw [chooseMoment_zero]; positivity) hJ

theorem prefix_phi_high_nonneg {a s i j : ℚ} {k K B : ℕ} (hn : 160 ≤ K+B)
    (hkB : (B : ℚ)+a+j=k) (hp : (K : ℚ)/((K+B : ℕ) : ℚ) ≤ 11/20)
    (ha0 : 0 ≤ a) (ha2 : a ≤ 2) (hs0 : -6 ≤ s) (hs6 : s ≤ 6)
    (hi : 0 ≤ i) (hj : 0 ≤ j) (hij : i+j ≤ 9) :
    0 ≤ phi K (K+B) (momentCubic (fun l => (k : ℚ)*firstMoment_f l+prefixY false a s i j l)) :=
  prefix_phi_of_J_nonneg false (by omega) hkB
    (prefix_J_high_nonneg hn hp ha0 ha2 hs0 hs6 hi hj hij)

theorem prefix_phi_high_strong_nonneg {i j : ℚ} {k K B : ℕ} (hn : 160 ≤ K+B)
    (hkB : (B : ℚ)+2+j=k) (hp : (K : ℚ)/((K+B : ℕ) : ℚ) ≤ 11/20)
    (hi : 0 ≤ i) (hj : 0 ≤ j) (hij : i+j ≤ 9) :
    0 ≤ phi K (K+B) (momentCubic (fun l => (k : ℚ)*firstMoment_f l+prefixY true 2 (-4) i j l)) :=
  prefix_phi_of_J_nonneg true (by omega) hkB
    (prefix_J_high_strong_nonneg hn hp hi hj hij)

#print axioms prefix_phi_high_nonneg
#print axioms prefix_phi_high_strong_nonneg

end HTTrees.ForestAnalytic
