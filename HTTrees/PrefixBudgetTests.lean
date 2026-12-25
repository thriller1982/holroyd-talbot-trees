module

public import HTTrees.PrefixBudgetBridge

@[expose] public section

namespace HTTrees.ForestAnalytic

open PowerSeries
open scoped PowerSeries

/-- The arithmetic test for III after the binomial denominators are
cleared. This lemma also handles the low-n cases once checked. -/
theorem prefix_phi_of_J_budget_nonneg (b : ℚ) {a s i j : ℚ} (strong : Bool)
    {k K B : ℕ} (hn : 3 ≤ K+B) (hkB : (B : ℚ)+a+j=k)
    (hJ : 0 ≤ momentJ (prefixFWithBudget b) (prefixYWithBudget b strong a s i j)
      (a+j) ((K : ℚ)/((K+B : ℕ) : ℚ)) (K+B : ℕ)) :
    0 ≤ phi K (K+B) (momentCubic (fun l => (k : ℚ)*(prefixFWithBudget b) l+prefixYWithBudget b strong a s i j l)) := by
  let n := K+B
  let p : ℚ := (K : ℚ)/n
  let Y := prefixYWithBudget b strong a s i j
  let W := fun l => (k : ℚ)*(prefixFWithBudget b) l+Y l
  have hn0 : (0 : ℚ) < n := by exact_mod_cast (show 0 < n by omega)
  have Hcancel : (n : ℚ)*p = K := by
    dsimp [p]
    field_simp
  have Hn : (n : ℚ) = (K : ℚ)+B := by exact_mod_cast (show n = K+B from rfl)
  have he : (n : ℚ)*(1-p)+(a+j)=k := by
    linear_combination Hn - Hcancel + hkB
  have H := chooseMoment_clear (n:=n) (K:=K) hn (prefixFWithBudget b) Y (a+j)
  dsimp only at H
  change ((n : ℚ)-1)*((n : ℚ)-2)*
      ((((n : ℚ)*(1-p)+(a+j))*(prefixFWithBudget b) 0+Y 0)*chooseMoment n K 0 +
        (((n : ℚ)*(1-p)+(a+j))*(prefixFWithBudget b) 1+Y 1)*chooseMoment n K 1 +
        (((n : ℚ)*(1-p)+(a+j))*(prefixFWithBudget b) 2+Y 2)*chooseMoment n K 2 +
        (((n : ℚ)*(1-p)+(a+j))*(prefixFWithBudget b) 3+Y 3)*chooseMoment n K 3) =
       chooseMoment n K 0 * momentJ (prefixFWithBudget b) Y (a+j) p n at H
  rw [he] at H
  change 0 ≤ phi K n (momentCubic W)
  rw [phi_momentCubic (Nat.le_add_right K B)]
  have hn' : (2 : ℚ) < n := by exact_mod_cast (show 2<n by omega)
  apply nonneg_of_mul_nonneg_right (a:=((n : ℚ)-1)*((n : ℚ)-2)) _ (mul_pos (by linarith) (sub_pos.mpr hn'))
  dsimp only [W]
  rw [H]
  exact mul_nonneg (by rw [chooseMoment_zero]; positivity) hJ

theorem prefixJInt_eq_budget (alt strong : Bool) {k K B : ℕ} (a s i j : ℤ)
    (hn : 0 < K+B) (hkB : (B : ℚ)+a+j=k) :
    (prefixJInt alt strong k K (K+B) a s i j : ℚ) =
      300000*((K+B : ℕ) : ℚ)*momentJ
        (prefixFWithBudget (prefixBudget alt)) (prefixYWithBudget (prefixBudget alt) strong a s i j)
        ((a : ℚ)+j) ((K : ℚ)/((K+B : ℕ) : ℚ)) (K+B : ℕ) := by
  let n : ℕ := K+B
  let p : ℚ := (K : ℚ)/n
  let f := prefixFWithBudget (prefixBudget alt)
  let Y := prefixYWithBudget (prefixBudget alt) strong a s i j
  have hn0 : (n : ℚ) ≠ 0 := by positivity
  have hnp : (n : ℚ)*p = K := by dsimp [p]; field_simp
  have hNK : (n : ℚ) = (K : ℚ)+B := by dsimp [n]; push_cast; rfl
  have hk' : (n : ℚ)*(1-p)+((a : ℚ)+j)=k := by linear_combination hkB - hnp + hNK
  unfold prefixJInt momentJ
  push_cast
  simp only [prefixFInt_eq_scaled,prefixYInt_eq_scaled]
  rw [← hNK]
  change _ = 300000*(n : ℚ)*
    ((((n : ℚ)*(1-p)+((a : ℚ)+j))*f 0+Y 0+
        p*(((n : ℚ)*(1-p)+((a : ℚ)+j))*f 1+Y 1))*(n-1)*(n-2) +
      (((n : ℚ)*(1-p)+((a : ℚ)+j))*f 2+Y 2)*p*(n*p-1)*(n-2) +
      (((n : ℚ)*(1-p)+((a : ℚ)+j))*f 3+Y 3)*p*(n*p-1)*(n*p-2))
  rw [hk',hnp]
  linear_combination
    -(300000*(((k : ℚ)*f 1+Y 1)*(n-1)*(n-2) +
             ((k : ℚ)*f 2+Y 2)*(K-1)*(n-2) +
             ((k : ℚ)*f 3+Y 3)*(K-1)*(K-2)))*hnp

theorem prefix_phi_of_int_nonneg (alt strong : Bool) {k K B : ℕ} (a s i j : ℤ)
    (hn : 3 ≤ K+B) (hkB : (B : ℚ)+a+j=k)
    (h : 0 ≤ prefixJInt alt strong k K (K+B) a s i j) :
    0 ≤ phi K (K+B) (momentCubic (fun l =>
      (k : ℚ)*prefixFWithBudget (prefixBudget alt) l+
        prefixYWithBudget (prefixBudget alt) strong a s i j l)) := by
  apply prefix_phi_of_J_budget_nonneg _ strong hn hkB
  have H : (0 : ℚ) ≤ prefixJInt alt strong k K (K+B) a s i j := by exact_mod_cast h
  rw [prefixJInt_eq_budget _ _ _ _ _ _ (by omega) hkB] at H
  exact nonneg_of_mul_nonneg_right (a:=300000*((K+B : ℕ) : ℚ)) H (by positivity)

theorem prefixBudget_J_affine_s (b : ℚ) (strong : Bool) (a i j p n s : ℚ) :
    let F (s : ℚ) := momentJ (prefixFWithBudget b) (prefixYWithBudget b strong a s i j) (a+j) p n
    F s = ((6-s)/12)*F (-6)+((s+6)/12)*F 6 := by
  cases strong <;> norm_num [momentJ,prefixYWithBudget,prefixAdjustment] <;> ring

#print axioms prefix_phi_of_int_nonneg
#print axioms prefixBudget_J_affine_s

end HTTrees.ForestAnalytic
