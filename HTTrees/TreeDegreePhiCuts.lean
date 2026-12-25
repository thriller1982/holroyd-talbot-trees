module

public import HTTrees.TreeDegreePhiThree
public import HTTrees.TreeDegreeDyadicCut
public import HTTrees.TreeDegreeCapScalar

@[expose] public section

namespace HTTrees.Exterior

open ForestAnalytic PowerSeries
open scoped PowerSeries

/-- Composition with a prescribed prefix depletes exactly its two quotas. -/
theorem degree_phi_after_prefix (H : ℚ⟦X⟧) (K B i j : ℕ) (hb : j≤B) {c : ℚ}
    (h : i≤K → phi (K-i) (K-i+(B-j)) H≤c*phi (K-i) (K-i+(B-j)) 1) :
    phi K (K+B) ((X^i*(1-X)^j)*H)≤c*phi K (K+B) (X^i*(1-X)^j) := by
  by_cases hk : i≤K
  · have E := HTTrees.phi_pow_prefix (1:ℚ⟦X⟧) K B hk hb
    rw [mul_one] at E
    rw [HTTrees.phi_pow_prefix H K B hk hb,E,quotaWeight,quotaWeight]
    exact h hk
  · have Z (F : ℚ⟦X⟧) : phi K (K+B) (X^i*F)=0 := by
      unfold phi
      apply Finset.sum_eq_zero
      intro q hq
      have hh := Finset.mem_range.mp hq
      rw [coeff_X_pow_mul',ite_eq_right (by omega : ¬ i≤q),zero_mul]
    rw [mul_assoc,Z,Z,mul_zero]

theorem degree_phi_X_half (K B : ℕ) (h : K≤B) :
    phi K (K+B) X≤(1/2)*phi K (K+B) 1 := by
  by_cases hk : K=0
  · subst K
    rw [phi_one]
    norm_num [phi,coeff_zero_X]
  rw [← pow_one (X:ℚ⟦X⟧),phi_monomial (Nat.le_add_right K B) 1,ite_eq_left (by omega),phi_one]
  rw [matching_choose_falling K B 1 (by omega)]
  simp only [matchingFalling,Finset.prod_range_one,Nat.sub_zero]
  have N0 : (0:ℚ)<↑(K+B) := by exact_mod_cast (show 0<K+B by omega)
  have H : ((K:ℚ)/↑(K+B))≤1/2 := by
    apply (div_le_iff₀ N0).mpr
    push_cast
    linarith only [(show (K:ℚ)≤B by exact_mod_cast h)]
  exact (mul_le_mul_of_nonneg_left H (by positivity : 0≤((K+B).choose K:ℚ))).trans_eq (mul_comm _ _)

theorem degree_phi_g_remainder (K B : ℕ) (h : K<B) (hb : 61≤B) :
    phi K (K+B) (1+momentX+(X*(1-X)^2)*(1+momentX+X*(1-X)^2))≤
      (147/100)*phi K (K+B) 1 := by
  have E (k b : ℕ) (H : k≤b) (J : 59≤b) : phi k (k+b) momentX≤(253/1000)*phi k (k+b) 1 := by
    apply (degree_phi_pair k b H (by omega)).trans
    apply mul_le_mul_of_nonneg_right _ (phi_nonneg _ _ coeffNN_one)
    have H' : (59:ℚ)≤b := by exact_mod_cast J
    apply (div_le_iff₀ (by linarith : 0<2*(2*(b:ℚ)-1))).mpr
    linarith
  let z : ℚ⟦X⟧ := X*(1-X)^2
  have A (k b : ℕ) (H : k≤b) (J : 59≤b) :
      phi k (k+b) (1+momentX+z)≤(1407/1000)*phi k (k+b) 1 := by
    have H1 := E k b H J
    have H2 := degree_phi_three k b J
    change phi k (k+b) z≤_ at H2
    simp only [phi_add]
    linarith only [H1,H2]
  have T' := degree_phi_after_prefix (1+momentX+z) K B 1 2 (by omega) (c:=1407/1000)
  rw [pow_one] at T'
  have T := T' (fun hk => A (K-1) (B-2) (by omega) (by omega))
  change phi K (K+B) (z*(1+momentX+z))≤_ at T
  have T2 := mul_le_mul_of_nonneg_left (degree_phi_three K B (by omega)) (by norm_num : (0:ℚ)≤1407/1000)
  change (1407/1000)*phi K (K+B) z≤_ at T2
  have M := E K B h.le (by omega)
  have N := phi_nonneg K (K+B) coeffNN_one
  change phi K (K+B) (1+momentX+z*(1+momentX+z))≤_
  simp only [phi_add]
  linarith only [T,T2,M,N]

theorem degree_phi_L_remainder (r K B : ℕ) (hr : 62≤r) (h : K≤B) (hb : r≤B) :
    let c := degreeCutFactor (1/(r:ℚ))
    phi K (K+B) (1+momentX+X*momentX^2+X*momentX^3)≤
      (1+c+c^2*(1+c)/2)*phi K (K+B) 1 := by
  let c := degreeCutFactor (1/(r:ℚ))
  have C : 0≤c := by
    have H : (62:ℚ)≤r := by exact_mod_cast hr
    have R : (1:ℚ)/(r:ℚ)≤1/62 := by
      exact one_div_le_one_div_of_le (by norm_num) H
    exact add_nonneg (by norm_num) (div_nonneg (by positivity) (by linarith))
  have Pair (k b : ℕ) (h : k≤b) (b0 : r-2≤b) :
      phi k (k+b) momentX≤c*phi k (k+b) 1 := by
    exact (degree_phi_pair k b h (by omega)).trans
      (mul_le_mul_of_nonneg_right (degree_pair_factor_le b0 hr) (phi_nonneg _ _ coeffNN_one))
  have Chain (F : ℚ⟦X⟧) (d : ℚ) (hd : 0≤d)
      (hf : ∀ k b : ℕ, k≤b → phi k (k+b) F≤d*phi k (k+b) 1)
      (n k b : ℕ) (hkb : k≤b) (hb : r-3+n≤b) :
      phi k (k+b) (momentX^n*F)≤(c^n*d)*phi k (k+b) 1 := by
    induction n generalizing k b with
    | zero => simpa only [pow_zero,one_mul] using hf k b hkb
    | succ n ih =>
      rw [pow_succ',mul_assoc]
      have S := degree_phi_after_prefix (momentX^n*F) k b 1 1 (by omega)
        (c:=c^n*d)
      simp only [pow_one] at S
      change ((1≤k) → _) → _ at S
      have W := S fun _ => ih (k-1) (b-1) (by omega) (by omega)
      change phi k (k+b) (momentX*(momentX^n*F))≤(c^n*d)*phi k (k+b) momentX at W
      have M := mul_le_mul_of_nonneg_left (Pair k b hkb (by omega))
        (mul_nonneg (pow_nonneg C n) hd)
      exact W.trans (M.trans_eq (by ring))
  have T2 := Chain X (1/2) (by norm_num) degree_phi_X_half 2 K B h (by omega)
  have T3 := Chain X (1/2) (by norm_num) degree_phi_X_half 3 K B h (by omega)
  rw [mul_comm _ X] at T2 T3
  have P := Pair K B h (by omega)
  change phi K (K+B) (1+momentX+X*momentX^2+X*momentX^3)≤(1+c+c^2*(1+c)/2)*_
  simp only [phi_add]
  calc
    _ ≤ phi K (K+B) 1+c*phi K (K+B) 1+
        (c^2*(1/2))*phi K (K+B) 1+(c^3*(1/2))*phi K (K+B) 1 :=
      add_le_add (add_le_add (add_le_add le_rfl P) T2) T3
    _ = _ := by ring

#print axioms degree_phi_L_remainder
#print axioms degree_phi_g_remainder

theorem degree_phi_mix_bound {K B : ℕ} {S : ℚ⟦X⟧} (hS : CoeffNN S) {F G : ℚ⟦X⟧} {c : ℚ}
    (h : ∀ k≤K, phi k (k+B) F≤c*phi k (k+B) G) :
    phi K (K+B) (S*F)≤c*phi K (K+B) (S*G) := by
  rw [phi_mixture (Nat.le_add_right K B),phi_mixture (Nat.le_add_right K B),Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  rw [show K+B-i=K-i+B by have hi' := Finset.mem_range.mp hi; omega]
  exact (mul_le_mul_of_nonneg_left (h (K-i) (by omega)) (hS i)).trans_eq (by ring)

theorem degree_phi_cutL_mixture {r K B : ℕ} (hr : 62≤r) (h : K≤B) (hb : r≤B)
    {S : ℚ⟦X⟧} (hS : CoeffNN S) :
    let c := degreeCutFactor (1/(r:ℚ))
    phi K (K+B) (S*singleCutL)≤(1+c+c^2*(1+c)/2)*phi K (K+B) (S*X) := by
  refine degree_phi_mix_bound (K:=K) (B:=B) (F:=singleCutL) (G:=X) hS ?_
  intro k hk
  let L : ℚ⟦X⟧ := 1+momentX+X*momentX^2+X*momentX^3
  have E : singleCutL=(X^1*(1-X)^0)*L := by simp only [singleCutL,L,pow_one,pow_zero,mul_one]; ring
  rw [E]
  let c := degreeCutFactor (1/(r:ℚ))
  have R := degree_phi_after_prefix L k B 1 0 (Nat.zero_le B) (c:=1+c+c^2*(1+c)/2)
    (fun _ => degree_phi_L_remainder r (k-1) (B-0) hr (by omega) (by omega))
  rw [pow_one,pow_zero,mul_one] at R ⊢
  exact R

theorem degree_phi_cutG_mixture {K B : ℕ} (h : K≤B) (hb : 61≤B)
    {S : ℚ⟦X⟧} (hS : CoeffNN S) :
    phi K (K+B) (S*singleCutG)≤(147/100)*phi K (K+B) (S*X) := by
  refine degree_phi_mix_bound (K:=K) (B:=B) (F:=singleCutG) (G:=X) hS ?_
  intro k hk
  let z : ℚ⟦X⟧ := X*(1-X)^2
  let F : ℚ⟦X⟧ := 1+momentX+z*(1+momentX+z)
  have E : singleCutG=(X^1*(1-X)^0)*F := by
    simp only [singleCutG,F,z,momentX,pow_one,pow_zero,mul_one]
    ring
  rw [E]
  have R := degree_phi_after_prefix F k B 1 0 (Nat.zero_le B) (c:=147/100)
    (fun _ => degree_phi_g_remainder (k-1) (B-0) (by omega) (by omega))
  rw [pow_one,pow_zero,mul_one] at R ⊢
  exact R

theorem degree_phi_cutG_failure_mixture {K B : ℕ} (h : K<B) (hb : 62≤B)
    {S : ℚ⟦X⟧} (hS : CoeffNN S) :
    phi K (K+B) (S*((1-X)*singleCutG))≤(147/100)*phi K (K+B) (S*momentX) := by
  rw [show S*((1-X)*singleCutG)=(1-X)*(S*singleCutG) by ring,
      show S*momentX=(1-X)*(S*X) by simp only [momentX]; ring,
      show K+B=K+(B-1)+1 by omega,phi_pascal (by omega),phi_pascal (by omega)]
  exact degree_phi_cutG_mixture (K:=K) (B:=B-1) (by omega) (by omega) hS

#print axioms degree_phi_cutL_mixture
#print axioms degree_phi_cutG_mixture
#print axioms degree_phi_cutG_failure_mixture

end HTTrees.Exterior
