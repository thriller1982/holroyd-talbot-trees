module

public import HTTrees.SpectralGraphAmbient
public import HTTrees.SpectralProjectionWeights
public import HTTrees.C1NormalizedMoments

@[expose] public section

namespace HTTrees.Exterior

open PowerSeries ForestAnalytic
open scoped BigOperators PowerSeries

theorem spectral_phi_weights (H : ℚ⟦X⟧) (s : ℕ) (hs : 1 ≤ s) :
    let P := phi (s+1) (2*(s+1)) (X*H)
    let T := phi (s+1) (2*(s+1)) (X*X*H)
    let P₀ := phi (s+1) (2*(s+1)) H
    phi s (2*s) H=P-T ∧ phi (s+1) (2*s) H=P₀-2*P+T := by
  intro P T P₀
  have EP : P=phi s (2*s+1) H := by
    dsimp [P]
    rw [show 2*(s+1)=(2*s+1)+1 by omega,phi_X_mul]
  have ET : T=phi (s-1) (2*s) H := by
    dsimp [T]
    rw [←pow_two,show s+1=(s-1)+2 by omega,show 2*((s-1)+2)=2*s+2 by omega,phi_X_pow_mul]
  have L := phi_pascal (k:=s) (M:=2*s) (by omega) H
  rw [sub_mul,one_mul,phi_sub,show s=(s-1)+1 by omega,phi_X_mul] at L
  simp only [Nat.sub_add_cancel hs] at L
  refine ⟨?_,?_⟩
  · rw [EP,ET,← L]
  · have R := phi_pascal (k:=s+1) (M:=2*s) (by omega) H
    have Q := phi_pascal (k:=s+1) (M:=2*s+1) (by omega) H
    rw [sub_mul,one_mul,phi_sub,phi_X_mul] at R Q
    have P0 : P₀=phi (s+1) (2*s+1+1) H := by dsimp [P₀]; congr 2
    rw [P0,EP,ET]
    linarith only [L,R,Q]

theorem spectral_forest_weight_sums {n s : ℕ} {G : SimpleGraph (Fin n)} (hs : 2 ≤ s)
    (a : Fin n→ℚ)
    (hC : ∀ j  ≤  s+1,
      coeff j (shiftedNormalized (headDeletion (spectralForestFamily G a)) (2*s)) =
        coeff j (forestH G Finset.univ ((2*(s+1):ℕ):ℤ)))
    (hd : DownwardFaces (headDeletion (spectralForestFamily G a)))
    (hS : ShiftedFaces (headDeletion (spectralForestFamily G a)))
    (he : FacesExtendTo (headDeletion (spectralForestFamily G a)) (2*s)) :
    let K := headDeletion (spectralForestFamily G a)
    let P := c1P G (s+1)
    let T := momentL G Finset.univ (s+1) (X*X)
    let P₀ := momentL G Finset.univ (s+1) 1
    (∑ j∈Finset.range (s+1), spectralBaseWeight K s s j)=P-T ∧
    (∑ j∈Finset.range (s+2), spectralBaseWeight K (s+1) s j)=P₀-2*P+T := by
  intro K P T P₀
  let H := forestH G Finset.univ ((2*(s+1):ℕ):ℤ)
  have f (q : ℕ) (hq : q  ≤  s+1) :
      phi q (2*s) (shiftedNormalized K (2*s))=phi q (2*s) H := by
    unfold phi
    apply Finset.sum_congr rfl
    intro j hj
    rw [hC j (by have := Finset.mem_range.mp hj; omega)]
  rw [spectralBaseWeight_sum (by omega) hd hS he,spectralBaseWeight_sum (by omega) hd hS he,f s (by omega),f (s+1) le_rfl]
  dsimp only [P,T,P₀,c1P]
  rw [momentL_eq_phi,momentL_eq_phi,momentL_eq_phi,one_mul]
  exact spectral_phi_weights H s (by omega)

#print axioms spectral_forest_weight_sums
end HTTrees.Exterior
