module

public import HTTrees.AtomicSingleVertex
public import HTTrees.ForestTemplateMix
public import HTTrees.MiddleMomentAveraging

@[expose] public section

namespace HTTrees.ForestAnalytic

open PowerSeries
open scoped PowerSeries

noncomputable def singleGeom (d : ℕ) : ℚ⟦X⟧ := ∑ i ∈ Finset.range d, momentX^i

theorem singleGeom_succ (d : ℕ) : singleGeom (d+1)=1+momentX*singleGeom d := by
  rw [singleGeom,Finset.sum_range_succ',singleGeom,Finset.mul_sum,pow_zero,add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  rw [pow_succ']

theorem singleAltBound_eq_phi (H K : ℚ⟦X⟧) (m d : ℕ) (hd : d≤m) :
    singleAltBound H K m d =
      phi m (2*m+1) ((X*singleGeom d+momentX^d)*H)+phi m (2*m) (X*singleGeom d*K) := by
  induction d generalizing m with
  | zero => simp [singleAltBound,singleGeom,quotaWeight,phi,show m+(m+1)=2*m+1 by omega]
  | succ d ih =>
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m≠0 by omega)
    rw [singleAltBound,ih m (by omega),singlePairPrefix,singleGeom_succ,pow_succ']
    have A (L F : ℚ⟦X⟧) : phi (m+1) (2*(m+1)+1) (momentX*(F*L))=phi m (2*m+1) (F*L) := by
      simpa only [pow_one, show 2*(m+1)+1=2*m+1+2*1 by omega] using
        phi_momentX_pow_mul (k:=m) (M:=2*m+1) 1 (by omega) (F*L)
    have B (L F : ℚ⟦X⟧) : phi (m+1) (2*(m+1)) (momentX*(F*L))=phi m (2*m) (F*L) := by
      simpa only [pow_one, show 2*(m+1)=2*m+2*1 by omega] using
        phi_momentX_pow_mul (k:=m) (M:=2*m) 1 (by omega) (F*L)
    have E₀ : (X*(1+momentX*singleGeom d)+momentX*momentX^d)*H =
        X*H + momentX*((X*singleGeom d+momentX^d)*H) := by ring
    have E₁ : X*(1+momentX*singleGeom d)*K = X*K+momentX*((X*singleGeom d)*K) := by ring
    rw [E₀,E₁,phi_add,phi_add,A,B,
      show 2*(m+1)+1=(2*m+2)+1 by omega, show 2*(m+1)=(2*m+1)+1 by omega,
      phi_X_mul,phi_X_mul,quotaWeight,quotaWeight]
    rw [show m+(m+2)=2*m+2 by omega,show m+(m+1)=2*m+1 by omega]
    ring

theorem singleAltBound_le_template (H K : ℚ⟦X⟧) (m d : ℕ) (hd : d≤m)
    (hS : CoeffNN (K-H)) :
    singleAltBound H K m d ≤
      phi m (2*m) (vertexTemplateF d*(K-H))+phi m (2*m+1) (vertexTemplateH d*H) := by
  rw [singleAltBound_eq_phi H K m d hd]
  have C2 : (C (2 : ℚ) : ℚ⟦X⟧)=2 := by rw [show (2:ℚ)=1+1 by norm_num,map_add,map_one]; norm_num
  have E : X*singleGeom d*K =
      X*singleGeom d*(K-H) + (X*singleGeom d)*H := by ring
  have T : vertexTemplateF d = X*singleGeom d+momentX*singleGeom d := by
    change (C 2*X-X^2)*singleGeom d = _
    rw [C2,momentX]
    ring
  have U : (X*singleGeom d+momentX^d)*H+(1-X)*(X*singleGeom d*H)=
      vertexTemplateH d*H := by
    rw [vertexTemplateH,T,momentX]
    ring
  have N : 0≤phi m (2*m) ((momentX*singleGeom d)*(K-H)) := by
    simp only [singleGeom,Finset.mul_sum,Finset.sum_mul,phi_sum]
    apply Finset.sum_nonneg
    intro i hi
    have hi' : i<d := Finset.mem_range.mp hi
    rw [← pow_succ']
    have R := phi_momentX_pow_mul (k:=m-(i+1)) (M:=2*(m-(i+1))) (i+1) (by omega) (K-H)
    rw [show m-(i+1)+(i+1)=m by omega,show 2*(m-(i+1))+2*(i+1)=2*m by omega] at R
    rw [R]
    exact phi_nonneg _ _ hS
  have P := phi_pascal (k:=m) (M:=2*m) (by omega) (X*singleGeom d*H)
  rw [E,phi_add,← P,add_left_comm,← phi_add,U,T,add_mul,phi_add]
  linarith only [N]

#print axioms singleAltBound_eq_phi
#print axioms singleAltBound_le_template

end HTTrees.ForestAnalytic
