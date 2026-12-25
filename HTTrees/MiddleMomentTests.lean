module

public import HTTrees.MomentBinom

@[expose] public section

namespace HTTrees.ForestAnalytic

theorem middle_phi_of_cubic {f Y : ℕ → ℚ} {K k : ℕ} (hK : K ≤ k) (hn : 3 ≤ K+k)
    (hp : ∀ p : ℚ, p ≤ 1/2 → 0 < momentJ f Y 0 p (K+k : ℕ)) :
    0 ≤ phi K (K+k) (momentCubic (fun i => (k : ℚ)*f i+Y i)) := by
  let n := K+k
  let p : ℚ := (K : ℚ)/n
  have hn0 : (0 : ℚ) < n := by exact_mod_cast (show 0 < n by omega)
  have hP : p ≤ 1/2 := by
    have H := (div_le_iff₀ hn0).2 (show (K : ℚ) ≤ (1/2)*(n : ℚ) by
      have hh : (K : ℚ) ≤ k := by exact_mod_cast hK
      dsimp [n]; rw [Nat.cast_add]; linarith)
    exact H
  have hN : (n : ℚ)*(1-p)=k := by
    dsimp [p]
    field_simp
    dsimp [n]; rw [Nat.cast_add]; ring
  have H := chooseMoment_clear (n:=n) (K:=K) hn f Y 0
  dsimp only at H
  simp only [add_zero] at H
  change ((n : ℚ)-1)*((n : ℚ)-2)*
      (((n : ℚ)*(1-p)*f 0+Y 0)*chooseMoment n K 0 +
        ((n : ℚ)*(1-p)*f 1+Y 1)*chooseMoment n K 1 +
        ((n : ℚ)*(1-p)*f 2+Y 2)*chooseMoment n K 2 +
        ((n : ℚ)*(1-p)*f 3+Y 3)*chooseMoment n K 3) =
       chooseMoment n K 0 * momentJ f Y 0 p n at H
  rw [hN] at H
  have hh : 0 ≤ chooseMoment n K 0 * momentJ f Y 0 p n := by
    apply mul_nonneg _ (hp p hP).le
    rw [chooseMoment_zero]
    positivity
  rw [phi_momentCubic (Nat.le_add_right K k)]
  have hn' : (2 : ℚ) < n := by exact_mod_cast (show 2 < n by omega)
  apply nonneg_of_mul_nonneg_right (a:=((n : ℚ)-1)*((n : ℚ)-2)) _ (mul_pos (by linarith) (sub_pos.mpr hn'))
  rwa [H]

theorem firstMoment_phi_test {K k : ℕ} (hK : K ≤ k) (hk : 1 ≤ k) :
    0 ≤ phi K (K+k) (momentCubic (fun i => (k : ℚ)*firstMoment_f i+firstMoment_Y i)) := by
  by_cases hn : 4 ≤ K+k
  · exact middle_phi_of_cubic hK (by omega) (fun p hp => firstMoment_cubic_certificate p hp _ hn)
  · have hk' : k ≤ 3 := by omega
    rw [phi_momentCubic (Nat.le_add_right K k)]
    interval_cases k <;> interval_cases K <;> norm_num [chooseMoment,firstMoment_f,firstMoment_Y,Nat.choose]

theorem gMoment_phi_test {K k : ℕ} (hK : K < k) :
    0 ≤ phi K (K+k) (momentCubic (fun i => (k : ℚ)*gMoment_f i+gMoment_Y i)) := by
  by_cases hn : 3 ≤ K+k
  · exact middle_phi_of_cubic hK.le hn (fun p hp => gMoment_cubic_certificate p hp _ hn)
  · have hk : 1 ≤ k := by omega
    have hk' : k ≤ 2 := by omega
    rw [phi_momentCubic (Nat.le_add_right K k)]
    interval_cases k <;> interval_cases K <;> norm_num [chooseMoment,gMoment_f,gMoment_Y,Nat.choose]

theorem fMoment_phi_test {K k : ℕ} (hK : K < k) :
    0 ≤ phi K (K+k) (momentCubic (fun i => (k : ℚ)*fMoment_f i+fMoment_Y i)) := by
  by_cases hn : 3 ≤ K+k
  · exact middle_phi_of_cubic hK.le hn (fun p hp => fMoment_cubic_certificate p hp _ hn)
  · have hk : 1 ≤ k := by omega
    have hk' : k ≤ 2 := by omega
    rw [phi_momentCubic (Nat.le_add_right K k)]
    interval_cases k <;> interval_cases K <;> norm_num [chooseMoment,fMoment_f,fMoment_Y,Nat.choose]

#print axioms firstMoment_phi_test
#print axioms gMoment_phi_test
#print axioms fMoment_phi_test

end HTTrees.ForestAnalytic
