module

public import HTTrees.ForestTemplateMix
public import HTTrees.TransitionSmallTransform
public import HTTrees.TransitionSmallVerified

@[expose] public section

namespace HTTrees.ForestAnalytic

open PowerSeries
open scoped PowerSeries

theorem phi_X_eq_binomial_mean (K B : ℕ) (hB : 0<B) :
    phi K (K+B) X = ((K : ℚ)/((K+B : ℕ) : ℚ))*phi K (K+B) 1 := by
  by_cases h : K=0
  · subst K; simp [phi]
  · have HE := chooseMoment_succ_mul (n:=K+B) (K:=K) (j:=0) (by omega)
    simp only [Nat.sub_zero,chooseMoment_zero] at HE
    rw [show (X : ℚ⟦X⟧)=X^1 by simp,phi_monomial (Nat.le_add_right K B),
      ← chooseMoment,phi_one]
    apply (mul_left_injective₀ (b:=((K+B : ℕ) : ℚ)) (by positivity))
    field_simp
    linarith only [HE]

theorem phi_transition_bound {r d j K l : ℕ} (hr : 2≤r) (hK : K<r) :
    let B := r-1+j
    phi K (K+B) (vertexTemplateF d+C (j : ℚ)*momentX^d) ≤
      ((l : ℚ)/100)*phi K (K+B) X+transitionIntercept r d j l r*phi K (K+B) 1 := by
  let B := r-1+j
  have hb : 0<B := by dsimp [B]; omega
  have hk : K≤B := by dsimp [B]; omega
  have H := transitionValueMinusSlope_le_intercept (r:=r) (d:=d) (j:=j) (l:=l) hK
  change transitionTemplateValue K B d j-((l : ℚ)/100)*((K : ℚ)/((K+B : ℕ) : ℚ)) ≤ _ at H
  rw [transitionTemplateValue_eq K B d j hk] at H
  have hp : 0<phi K (K+B) 1 := by
    rw [phi_one]
    exact_mod_cast Nat.choose_pos (Nat.le_add_right K B)
  have HI := (div_le_iff₀ hp).mp (sub_le_iff_le_add.mp H)
  change phi K (K+B) (vertexTemplateF d+C (j : ℚ)*momentX^d) ≤
      ((l : ℚ)/100)*phi K (K+B) X+transitionIntercept r d j l r*phi K (K+B) 1
  rw [phi_X_eq_binomial_mean K B hb]
  linear_combination HI

theorem phi_momentX_pow_vanish {K M d : ℕ} (h : K<d) (S : ℚ⟦X⟧) :
    phi K M (momentX^d*S)=0 := by
  rw [momentX,mul_pow,mul_assoc,phi_X_pow_zero_of_lt h]

variable {V : Type*} [DecidableEq V]

theorem forestTemplateNumerator_le_transition {G : SimpleGraph V} (hG : G.IsAcyclic)
    {D : Finset V} {v : V} (hv : v∈D) {r d l : ℕ} (hr : 2≤r)
    (hm : IsAdmissible G D (2*r)) :
    forestTemplateNumerator G D v r d ≤ (l : ℚ)/100*momentL G D r (X*X)+
      transitionIntercept r d 0 l r*momentL G D r X+
      (transitionIntercept r d 1 l r-transitionIntercept r d 0 l r)*vertexMomentL G D v r 1 := by
  apply forestTemplateNumerator_le_of_affine hG hv (by omega) hm
  · intro K hk
    simpa only [Nat.cast_zero,map_zero,zero_mul,add_zero] using phi_transition_bound (d:=d) (j:=0) (l:=l) hr hk
  · intro K hk
    simpa only [Nat.sub_add_cancel (show 1≤r by omega),Nat.cast_one,map_one,one_mul,vertexTemplateH] using
      phi_transition_bound (d:=d) (j:=1) (l:=l) hr hk

/-- At d=r the vertex-dependent term vanishes and the entire mixture
can use the right column, including the vertex-free part. -/
theorem forestTemplateNumerator_le_transition_last {G : SimpleGraph V} (hG : G.IsAcyclic)
    {D : Finset V} {v : V} {r l : ℕ} (hr : 2≤r)
    (hm : IsAdmissible G D (2*r)) :
    forestTemplateNumerator G D v r r ≤ (l : ℚ)/100*momentL G D r (X*X)+
      transitionIntercept r r 1 l r*momentL G D r X := by
  let S := forestH G D (2*r)
  have HR (F : ℚ⟦X⟧) :
      momentL G D r (X*F) = phi (r-1) (2*r-1) (F*S) := by
    rw [momentL_eq_phi,mul_assoc]
    have HX := phi_X_mul (r-1) (2*r-1) (F*S)
    rw [show r-1+1=r by omega,show 2*r-1+1=2*r by omega] at HX
    exact HX
  have h : vertexMomentL G D v r (momentX^r)=0 := by
    rw [vertexMomentL_eq_phi G D v (by omega),phi_momentX_pow_vanish (by omega : r-1<r)]
  rw [forestTemplateNumerator,h,add_zero,← vertexTemplateF_mul_X,HR,HR,
    show (X : ℚ⟦X⟧)=X*1 by simp,HR,one_mul]
  have H := phi_mix_affine (k:=r-1) (B:=r) (F:=vertexTemplateF r) (S:=S)
      (a:=(l : ℚ)/100) (b:=transitionIntercept r r 1 l r)
      (coeffNN_forestH hG hm) (by
        intro K hK
        have E := phi_transition_bound (r:=r) (d:=r) (j:=1) (K:=K) (l:=l) hr (by omega)
        simp only [Nat.sub_add_cancel (show 1≤r by omega),Nat.cast_one,map_one,
          one_mul,phi_add] at E
        have E0 : phi K (K+r) (momentX^r)=0 := by
          simpa only [mul_one] using phi_momentX_pow_vanish (M:=K+r) (by omega : K<r) (1 : ℚ⟦X⟧)
        rw [E0,add_zero] at E
        exact E)
  simp only [mul_one]
  rwa [show r-1+r=2*r-1 by omega] at H

#print axioms forestTemplateNumerator_le_transition
#print axioms forestTemplateNumerator_le_transition_last

end HTTrees.ForestAnalytic
