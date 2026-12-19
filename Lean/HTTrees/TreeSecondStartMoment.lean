module

public import HTTrees.TreeDegreePhiThree
public import HTTrees.TreeDegreePhiCuts
public import HTTrees.ForestTemplateMix
public import HTTrees.TreeInitialPairMomentBridge

@[expose] public section

namespace HTTrees.Exterior

open ForestAnalytic PowerSeries
open scoped PowerSeries

theorem second_start_failure_three_affine (K B : ℕ) (hb : 62≤B) :
    (2052/10000)*phi K (K+B) 1+(1026/1000)*((40/100)*phi K (K+B) 1-phi K (K+B) X)≤
      phi K (K+B) ((1-X)^3) := by
  let b : ℚ := B
  let N : ℚ := (K+B:ℕ)
  let s : ℚ := (K:ℚ)/N
  let t : ℚ := b/N
  let f := matchingFalling B K 3
  have B62 : (62:ℚ)≤b := by change (62:ℚ)≤(B:ℚ); exact_mod_cast hb
  have BN : b≤N := by dsimp [b,N]; push_cast; linarith only [show (0:ℚ)≤(K:ℚ) from by positivity]
  have N0 : 0<N := by linarith
  have N1 : 0<N-1 := by linarith
  have N2 : 0<N-2 := by linarith
  have h0 : 0≤t := by dsimp [t]; positivity
  have TS : t+s=1 := by
    dsimp [t,s,b,N]
    have Hp : (0:ℚ)<↑(K+B) := N0
    rw [← add_div,← Nat.cast_add,Nat.add_comm B K,div_self Hp.ne']
  have F : f=(b/N)*((b-1)/(N-1))*((b-2)/(N-2)) := by
    dsimp [f,matchingFalling,b,N]
    rw [Finset.prod_range_succ,Finset.prod_range_succ,Finset.prod_range_one,Nat.sub_zero]
    rw [Nat.cast_sub (show 1≤B by omega),Nat.cast_sub (show 2≤B by omega),
      Nat.cast_sub (show 1≤B+K by omega),Nat.cast_sub (show 2≤B+K by omega),Nat.add_comm B K]
    norm_num
  have F1 : (61/62)*t≤(b-1)/(N-1) := by
    have H : (61/62)*b≤b-1 := by linarith
    have H' := div_le_div_of_nonneg_left (show 0≤b-1 by linarith) N1 (show N-1≤N by linarith)
    rw [← mul_div_assoc]
    exact (div_le_div_of_nonneg_right H N0.le).trans H'
  have F2 : (60/62)*t≤(b-2)/(N-2) := by
    have H : (60/62)*b≤b-2 := by linarith
    have H' := div_le_div_of_nonneg_left (show 0≤b-2 by linarith) N2 (show N-2≤N by linarith)
    rw [← mul_div_assoc]
    exact (div_le_div_of_nonneg_right H N0.le).trans H'
  have D : (95/100)*t^3≤f := by
    have H := mul_le_mul F1 F2 (by positivity) (div_nonneg (by linarith) N1.le)
    have H' := mul_le_mul_of_nonneg_left H h0
    rw [F]
    change (95/100)*t^3≤t*((b-1)/(N-1))*((b-2)/(N-2))
    have L := mul_le_mul_of_nonneg_right (by norm_num : (95/100:ℚ)≤(61/62)*(60/62)) (pow_nonneg h0 3)
    linarith only [H',L] 
  have Tang : (216/1000)+(108/100)*(40/100-s)≤t^3 := by
    have M := mul_nonneg (sq_nonneg (t-6/10)) (show 0≤t+12/10 by linarith)
    nlinarith only [M,TS]
  have C : (2052/10000)+(1026/1000)*(40/100-s)≤f := by
    have H := mul_le_mul_of_nonneg_left Tang (by norm_num : (0:ℚ)≤95/100)
    linarith only [H,D]
  have Z : phi K (K+B) ((1-X)^3)=phi K (K+B) 1*f := by
    have E := HTTrees.phi_pow_prefix (1:ℚ⟦X⟧) K B (i:=0) (j:=3) (by omega) (by omega)
    rw [pow_zero,one_mul,mul_one,Nat.sub_zero,quotaWeight,phi_one] at E
    rw [E,phi_one]
    rw [Nat.choose_symm_add (a:=K) (b:=B-3),Nat.choose_symm_add (a:=K) (b:=B),
      Nat.add_comm K B,Nat.add_comm K (B-3),show B-3+K=B+K-3 by omega]
    exact matching_choose_falling B K 3 (by omega)
  have V := phi_X_eq_binomial_mean K B (by omega)
  rw [phi_one,mul_comm] at V
  change phi K (K+B) X=((K+B).choose K:ℚ)*s at V
  rw [Z,V,phi_one]
  have W := mul_le_mul_of_nonneg_left C (show 0≤((K+B).choose K:ℚ) by positivity)
  linarith only [W]

theorem second_start_failure_mixture {K B : ℕ} (hb : 62≤B) {H : ℚ⟦X⟧} (hH : CoeffNN H) :
    (2052/10000)*phi K (K+B) H+(1026/1000)*((40/100)*phi K (K+B) H-phi K (K+B) (X*H))≤
      phi K (K+B) ((1-X)^3*H) := by
  have R := phi_mix_affine (k:=K) (B:=B) (S:=H) (F:= -((1-X)^3)) (a:=1026/1000)
    (b:= -2052/10000-(1026/1000)*(40/100)) hH (fun k _ => by
      have W := second_start_failure_three_affine k B hb
      rw [show -(1-X:ℚ⟦X⟧)^3=0-(1-X)^3 by ring,phi_sub]
      have E : phi k (k+B) 0=0 := by simp [phi]
      rw [E]
      linarith only [W])
  rw [show -((1-X:ℚ⟦X⟧)^3)*H=0-((1-X)^3*H) by ring,phi_sub] at R
  have E : phi K (K+B) 0=0 := by simp [phi]
  rw [E] at R
  linarith only [R]

#print axioms second_start_failure_mixture

theorem second_start_graph_moments {V : Type*} [LinearOrder V]
    {G : SimpleGraph V} (hG : G.IsAcyclic) {D : Finset V} {r : ℕ} (hr : 62≤r)
    (hm : IsAdmissible G D (2*r:ℤ))
    (hmean : momentL G D r (X^3)≤(40/100)*momentL G D r (X^2)) :
    let P₂ := momentL G D r (X^2)
    let H := forestH G D (2*r:ℤ)
    (2052/10000)*P₂≤phi (r-2) (2*r-2) ((1-X)^3*H) ∧
    phi (r-3) (2*r-3) ((1-X)^2*H)≤(154/1000)*P₂ := by
  let H := forestH G D (2*r:ℤ)
  have H0 : CoeffNN H := coeffNN_forestH hG hm
  have B (f : ℚ⟦X⟧) : momentL G D r (X^2*f)=phi (r-2) (2*r-2) (f*H) := by
    rw [momentL_eq_phi,mul_assoc]
    have Q := phi_X_pow_mul (r-2) (2*r-2) 2 (f*H)
    rwa [show r-2+2=r by omega,show 2*r-2+2=2*r by omega] at Q
  have B0 := B (1:ℚ⟦X⟧)
  have B1 := B (X:ℚ⟦X⟧)
  rw [mul_one,one_mul] at B0
  rw [mul_comm (X^2) X,← pow_succ' X 2] at B1
  have C := second_start_failure_mixture (K:=r-2) (B:=r) hr H0
  rw [show r-2+r=2*r-2 by omega,← B0,← B1] at C
  have F : phi (r-2) (r-2+r) (H*(X*(1-X)^2))≤(154/1000)*phi (r-2) (r-2+r) (H*1) :=
    degree_phi_mix_bound (K:=r-2) (B:=r) (F:=X*(1-X)^2) (G:=1) H0
      (c:=154/1000) (fun k _ => degree_phi_three k r (by omega))
  rw [show r-2+r=2*r-2 by omega,mul_one,← B0,
    show H*(X*(1-X)^2)=X*((1-X)^2*H) by ring] at F
  have W := phi_X_mul (r-3) (2*r-3) ((1-X)^2*H)
  rw [show r-3+1=r-2 by omega,show 2*r-3+1=2*r-2 by omega] at W
  rw [W] at F
  change (2052/10000)*momentL G D r (X^2)≤phi (r-2) (2*r-2) ((1-X)^3*H) ∧ _
  exact ⟨by linarith only [C,hmean],F⟩

theorem second_start_i1_i2 {a d x g k : ℚ}
    (a0 : 362/1000≤a) (d0 : 774/1000≤d) (x1 : x≤49/100)
    (i1 : a*g+d-x-k≤x) (i2 : g≤8/10 ∨ k≤(154/1000)*a) :
    g≤8/10 := by
  rcases i2 with H|H
  · exact H
  · by_contra! R
    have H' := mul_lt_mul_of_pos_right R (show 0<a by linarith only [a0])
    linarith only [H,H',a0,d0,x1,i1]

#print axioms second_start_graph_moments
#print axioms second_start_i1_i2

end HTTrees.Exterior
