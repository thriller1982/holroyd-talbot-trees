module

public import HTTrees.PrefixBudgetTests

@[expose] public section

namespace HTTrees.ForestAnalytic

open PowerSeries
open scoped PowerSeries

theorem prefix_B_arith {k a j : ℕ} (hk : 60 ≤ k) (ha : a ≤ 2) (hj : j ≤ 9) :
    (((k-a-j : ℕ) : ℚ))+(a : ℚ)+j = k := by
  rw [Nat.cast_sub (by omega : j ≤ k-a),Nat.cast_sub (by omega : a ≤ k)]
  ring

theorem prefix_p_le {k a j K : ℕ} (hk : 100 ≤ k) (ha : a ≤ 2) (hj : j ≤ 9)
    (hK : K ≤ k) : (K : ℚ)/((K+(k-a-j) : ℕ) : ℚ) ≤ 11/20 := by
  have Hpos : 0 < ((K+(k-a-j) : ℕ) : ℚ) := by
    exact_mod_cast (show 0 < K+(k-a-j) by omega)
  rw [div_le_iff₀ Hpos]
  have Hbound : 9*K ≤ 11*(k-a-j) := by omega
  have H' : (9 : ℚ)*K ≤ 11*((k-a-j : ℕ) : ℚ) := by exact_mod_cast Hbound
  rw [Nat.cast_add]
  linarith

theorem prefix_small_J_checked {k a i j K : ℕ} {strong : Bool} {s : ℤ}
    (hk : 60 ≤ k) (ha : a ≤ 2) (hij : i+j ≤ 9) (hKi : K+i ≤ k)
    (hgate : K+(k-a-j) < 160)
    (hmode : (s,strong) ∈ prefixCheckModes false a)
    (h : prefixRankCheck k a false = true) :
    0 ≤ prefixJ strong a s i j ((K : ℚ)/((K+(k-a-j) : ℕ) : ℚ)) (K+(k-a-j) : ℕ) := by
  let n := K+(k-a-j)
  have hn : 0 < n := by dsimp [n]; omega
  have HH := prefixRankCheck_interpolate h hij hKi (Or.inr hgate) hmode
  change 0 ≤ prefixJInt false strong k K n (a : ℤ) s (i : ℤ) (j : ℤ) at HH
  have HI : (0 : ℚ) ≤ prefixJInt false strong k K n (a : ℤ) s (i : ℤ) (j : ℤ) := by
    exact_mod_cast HH
  have Hb := prefix_B_arith hk ha (show j≤9 by omega)
  have Hnat : (n : ℚ)-(K : ℚ)+(a : ℚ)+j=k := by dsimp [n]; push_cast; linarith
  rw [prefixJInt_standard strong _ _ _ _ hn (by exact_mod_cast Hnat)] at HI
  push_cast at HI
  exact nonneg_of_mul_nonneg_right (a:=300000*(n : ℚ)) HI (by positivity)

theorem prefix_phi_regular_binomial {k a i j K : ℕ} {s : ℚ}
    (hk : 100 ≤ k) (ha : a ≤ 2) (hij : i+j ≤ 9) (hK : K ≤ k-i)
    (hs0 : -6 ≤ s) (hs6 : s ≤ 6)
    (checked : K+(k-a-j) < 160 → prefixRankCheck k a false = true) :
    0 ≤ phi K (K+(k-a-j))
      (momentCubic (fun l => (k : ℚ)*firstMoment_f l+prefixY false a s i j l)) := by
  have Hj : j ≤ 9 := by omega
  have Hb := prefix_B_arith (show 60≤k by omega) ha Hj
  by_cases hn : 160 ≤ K+(k-a-j)
  · exact prefix_phi_high_nonneg hn Hb (prefix_p_le hk ha Hj (by omega))
      (by positivity) (by exact_mod_cast ha) hs0 hs6 (by positivity) (by positivity) (by exact_mod_cast hij)
  apply prefix_phi_of_J_nonneg false (by omega) Hb
  let n := K+(k-a-j)
  let p := (K : ℚ)/(n : ℚ)
  let F (z : ℚ) := prefixJ false a z i j p n
  have Hlo : 0 ≤ F (-6) := by
    have H := prefix_small_J_checked (show 60≤k by omega) ha hij (show K+i ≤ k by omega)
      (show K+(k-a-j)<160 by omega) (s:= -6) (strong:=false)
      (by simp [prefixCheckModes]) (checked (by omega))
    simpa [F,p,n] using H
  have Hhi : 0 ≤ F 6 := by
    have H := prefix_small_J_checked (show 60≤k by omega) ha hij (show K+i ≤ k by omega)
      (show K+(k-a-j)<160 by omega) (s:= 6) (strong:=false)
      (by simp [prefixCheckModes]) (checked (by omega))
    simpa [F,p,n] using H
  have He : F s = ((6-s)/12)*F (-6)+((s+6)/12)*F 6 := by
    dsimp [F,prefixJ]
    norm_num [prefixY,momentJ] <;> ring
  change 0 ≤ F s
  rw [He]
  exact add_nonneg (mul_nonneg (by linarith) Hlo) (mul_nonneg (by linarith) Hhi)

theorem prefix_phi_strong_binomial {k i j K : ℕ}
    (hk : 100 ≤ k) (hij : i+j ≤ 9) (hK : K ≤ k-i)
    (checked : K+(k-2-j) < 160 → prefixRankCheck k 2 false = true) :
    0 ≤ phi K (K+(k-2-j))
      (momentCubic (fun l => (k : ℚ)*firstMoment_f l+prefixY true 2 (-4) i j l)) := by
  have Hj : j ≤ 9 := by omega
  have Hb := prefix_B_arith (show 60≤k by omega) (a:=2) (by omega) Hj
  by_cases hn : 160 ≤ K+(k-2-j)
  · exact prefix_phi_high_strong_nonneg hn Hb (prefix_p_le hk (a:=2) (by omega) Hj (by omega))
      (by positivity) (by positivity) (by exact_mod_cast hij)
  apply prefix_phi_of_J_nonneg true (by omega) Hb
  have H := prefix_small_J_checked (show 60≤k by omega) (a:=2) (by omega) hij (show K+i ≤ k by omega)
      (show K+(k-2-j)<160 by omega) (s:= -4) (strong:=true)
      (by simp [prefixCheckModes]) (checked (by omega))
  simpa using H

theorem prefix_phi_extra_binomial {k a i j K : ℕ}
    (hk : 60 ≤ k) (ha : a ≤ 2) (hij : i+j ≤ 9) (hK : K ≤ k-i)
    (checked : prefixRankCheck k a true = true) :
    let alt := (a==2) && decide (7≤j)
    0 ≤ phi K (K+(k-a-j))
      (momentCubic (fun l => (k : ℚ)*prefixFWithBudget (prefixBudget alt) l+
        prefixYWithBudget (prefixBudget alt) false a 0 i j l)) := by
  let alt := (a==2) && decide (7≤j)
  have H := prefixRankCheck_interpolate checked hij (show K+i ≤ k by omega) (Or.inl rfl)
    (s:=0) (strong:=false) (by simp [prefixCheckModes])
  change 0 ≤ prefixJInt alt false k K (K+(k-a-j)) (a : ℤ) 0 (i : ℤ) (j : ℤ) at H
  have HH := prefix_phi_of_int_nonneg alt false (a : ℤ) 0 (i : ℤ) (j : ℤ)
    (by omega : 3 ≤ K+(k-a-j)) (by
      push_cast
      exact prefix_B_arith hk ha (by omega)) H
  push_cast at HH
  exact HH

#print axioms prefix_phi_regular_binomial
#print axioms prefix_phi_strong_binomial
#print axioms prefix_phi_extra_binomial

end HTTrees.ForestAnalytic
