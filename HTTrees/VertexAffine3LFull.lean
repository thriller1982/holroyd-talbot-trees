module

public import HTTrees.VertexAffine3LHigh
public import HTTrees.VertexAffineBridge

@[expose] public section

namespace HTTrees.ForestAnalytic

open PowerSeries
open scoped PowerSeries

theorem vertexAffine3L_smallCheck : vertexAffineSmallCheck 6 0 vertexAffine3L_f = true := by
  decide +kernel

theorem vertexAffine3L_as_series (r : ℕ) :
    momentPolynomial 6 (fun i => (r : ℚ)*vertexAffine3L_f i+vertexAffineY r i) =
      C (r : ℚ)*(C (93/50)*X+C (883/10000)-vertexTemplateF 3)+C (vertexAffineError r) := by
  have HF0 : C (vertexAffine3L_f 0)=C (883/10000) := by norm_num [vertexAffine3L_f]
  have HF1 : C (vertexAffine3L_f 1)=C (93/50)-C (2 : ℚ) := by
    rw [← map_sub]; congr 1; norm_num [vertexAffine3L_f]
  have HC2 : (C (2 : ℚ) : ℚ⟦X⟧)=2 := by rw [show (2:ℚ)=1+1 by norm_num,map_add,map_one]; norm_num
  simp only [momentPolynomial,Finset.sum_range_succ,Finset.sum_range_zero,pow_zero,zero_add,mul_one,
    vertexTemplateH,vertexTemplateF,momentX,vertexAffineY]
  simp only [map_add,map_mul,HF0,HF1]
  simp only [vertexAffine3L_f]
  norm_num [map_add,map_sub,map_mul,map_natCast,map_intCast,map_ofNat,map_one,map_neg,map_zero,HC2,
    ite_true,ite_false,Nat.reduceEqDiff,pow_one,add_zero,zero_add,mul_zero,zero_mul]
  ring

set_option maxHeartbeats 1500000 in
theorem vertexAffine3L_affine {K r : ℕ} (hK : K<r) (hr : 5≤r)
    (hSkip : 6≠10 ∨ K<r-1+0) :
    let B := r-1+0
    phi K (K+B) (vertexTemplateF 3) ≤
      ((93/50)*((K : ℚ)/((K+B : ℕ) : ℚ))+(883/10000)+vertexAffineError r/(r : ℚ))*phi K (K+B) 1 := by
  let B := r-1+0
  have HB : 0<B := by dsimp [B]; omega
  have H0 : 0≤phi K (K+B) (momentPolynomial 6 (fun i => (r : ℚ)*vertexAffine3L_f i+vertexAffineY r i)) := by
    by_cases hN : K+B<32
    · exact vertexAffineSmall_of_check vertexAffine3L_smallCheck hr hK hN hSkip
    · have hY : vertexAffine3L_Y = fun i => if i=0 then (35/100 : ℚ) else 0 := by ext i; cases i <;> rfl
      have Hn : 32≤K+(r-1+0) := by change 32≤K+B; omega
      have Hpoly : ∀ p : ℚ, 0≤p → p≤1/2 → ∀ n : ℕ, 32≤n →
          0≤(clearedMomentPoly 6 vertexAffine3L_f vertexAffine3L_Y (1-(0 : ℕ)) p).eval (n : ℚ) := by
        intro p hp hph n hn
        simpa [vertexAffine3L_poly] using vertexAffine3L_high p hp hph n hn
      exact vertexAffineHigh_of_cert (m:=6) (j:=0) (f:=vertexAffine3L_f) (Y:=vertexAffine3L_Y)
        (by decide) (by decide) Hpoly hK Hn hY
  exact vertexAffine_phi_imp (K:=K) (B:=B) (r:=r) (m:=6) (f:=vertexAffine3L_f) (Y:=vertexAffineY r) HB (by omega) (vertexAffine3L_as_series r) H0

#print axioms vertexAffine3L_affine

end HTTrees.ForestAnalytic
