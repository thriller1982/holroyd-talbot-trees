module

public import HTTrees.SingleVertexGeometric

@[expose] public section

namespace HTTrees.ForestAnalytic

open PowerSeries
open scoped PowerSeries

theorem single_vertex_S3 {a Q u : ℚ} (ha : a≤38766/100000) (hu : 0≤u) (hu' : u≤1/5)
    (hQlo : a<32/100 → 1/(1+(32/100)+1/27)≤Q)
    (hQhi : 32/100≤a → 1-(1/2-a)/(61234/100000)+(53/100)*u≤Q) :
    (145/100)*a ≤ (6996875/10000000-(34/100)*u)*Q := by
  let c : ℚ := 6996875/10000000-(34/100)*u
  have hc : 0≤c := by dsimp [c]; linarith
  by_cases h : a<32/100
  · have L := mul_le_mul_of_nonneg_left (hQlo h) hc
    change (145/100)*a≤c*Q
    dsimp [c] at L ⊢
    linarith only [L,h,hu']
  · have hqa := mul_le_mul_of_nonneg_left (hQhi (by linarith)) hc
    have hc' : 0≤145/100-c/(61234/100000) := by dsimp [c]; linarith
    have U := mul_nonneg hc' (sub_nonneg.mpr ha)
    have E : 0≤u*((6996875/10000000)*(53/100)-
        (34/100)*(1-(1/2-38766/100000)/(61234/100000))-(34/100)*(53/100)*u) :=
      mul_nonneg hu (by linarith only [hu'])

    change (145/100)*a≤c*Q
    dsimp [c] at hqa U ⊢
    nlinarith only [hqa,U,E]

private theorem raw_single_alt_split (H K : ℚ⟦X⟧) (m d : ℕ) (hd : d≤m) :
    singleAltBound H K m d =
      phi m (2*m) (X*singleGeom d*(K-H))+phi m (2*m+1) (vertexTemplateH d*H) := by
  rw [singleAltBound_eq_phi H K m d hd]
  have C2 : (C (2 : ℚ) : ℚ⟦X⟧)=2 := by rw [show (2:ℚ)=1+1 by norm_num,map_add,map_one]; norm_num
  have E : X*singleGeom d*K =
      X*singleGeom d*(K-H) + (X*singleGeom d)*H := by ring
  have U : (X*singleGeom d+momentX^d)*H+(1-X)*(X*singleGeom d*H)=
      vertexTemplateH d*H := by
    rw [vertexTemplateH]
    change _ = ((C 2*X-X^2)*singleGeom d+momentX^d)*H
    rw [C2,momentX]
    ring
  have P := phi_pascal (k:=m) (M:=2*m) (by omega) (X*singleGeom d*H)
  rw [E,phi_add,← P,add_left_comm,← phi_add,U]

theorem singleAltBound_large_rank_affine (H K : ℚ⟦X⟧) (r d : ℕ)
    (hr : 5≤r) (hd₁ : 1≤d) (hd₂ : d≤r-1) (hH : CoeffNN H) (hS : CoeffNN (K-H)) :
    singleAltBound H K (r-1) d ≤
      (145/100)*(phi (r-1) (2*r-2) (X*(K-H))+phi (r-1) (2*r-1) (X*H))+
        (3003125/10000000+(34/100)/(r : ℚ))*phi (r-1) (2*r-1) H := by
  rw [raw_single_alt_split H K (r-1) d hd₂,show 2*(r-1)=2*r-2 by omega,
    show 2*r-2+1=2*r-1 by omega]
  have A := phi_mix_affine (k:=r-1) (B:=r-1) (F:=X*singleGeom d) (a:=145/100) (b:=0) hS
    (by
      intro i hi
      have E := phi_X_singleGeom_bound d hi
      have N := phi_nonneg i (i+(r-1)) coeffNN_X
      linarith only [E,N])
  rw [zero_mul,add_zero,show r-1+(r-1)=2*r-2 by omega] at A
  have B := phi_mix_affine (k:=r-1) (B:=r) (F:=vertexTemplateH d)
    (a:=145/100) (b:=3003125/10000000+(34/100)/(r : ℚ)) hH (by
      intro i hi
      have L (j : ℕ) (hj : 1≤j) : phi i (i+r) (vertexTemplateH j)≤phi i (i+r) (vertexTemplateH 1) := by
        induction j, hj using Nat.le_induction with
        | base => exact le_rfl
        | succ d hd ih => exact (vertexTemplateH_phi_antitone_step (by omega : i<r)).trans ih
      have J := template_firstRow_affine true (K:=i) (r:=r) (by omega) hr
      simp only [ite_true,show r-1+1=r by omega] at J
      exact (L d hd₁).trans J)
  rw [show r-1+r=2*r-1 by omega] at B
  linarith only [A,B]

#print axioms single_vertex_S3
#print axioms singleAltBound_large_rank_affine

end HTTrees.ForestAnalytic
