module

public import HTTrees.TreeInitialPairPrefixEnvelope

@[expose] public section

namespace HTTrees.Exterior

open ForestAnalytic PowerSeries
open scoped PowerSeries

theorem pair_grid_block_poly {z : ℕ} (hz : 1≤z) (hz' : z≤256) :
    initialGridPoly 10 (512+z)=X+momentX*initialGridPoly 8 z ∧
    initialGridPoly 10 (768+z)=(2*X-X^2)+(1-X)^2*initialGridPoly 8 z ∧
    initialGridPoly 10 (257-z)=X^2*initialGridPoly 8 (257-z) ∧
    (2 < z → initialGridPoly 10 (513-z)=X^2+momentX*initialGridPoly 8 (257-z)) := by
  have E1 (z : ℕ) : (2:ℕ)^9<512+z ↔ 0<z := by norm_num
  have E2 (z : ℕ) : (2:ℕ)^9<768+z := by norm_num; omega
  have E3 : ¬(768+z-2^9)≤2^8 := by norm_num; omega
  have pow9 : 2^9=512 := by decide
  have pow8 : 2^8=256 := by decide
  refine ⟨?_,?_,?_,?_⟩
  · rw [initialGridPoly,ite_eq_right (by rw [pow9]; omega),show 512+z-2^9=z by rw [pow9]; omega,
        initialGridPoly,ite_eq_left (by rw [pow8]; omega),momentX]
    ring
  · rw [initialGridPoly,ite_eq_right (by rw [pow9]; omega),initialGridPoly,ite_eq_right E3,
        show 768+z-2^9-2^8=z by rw [pow9,pow8]; omega]
    ring
  · rw [initialGridPoly,ite_eq_left (by rw [pow9]; omega),initialGridPoly,ite_eq_left (by rw [pow8]; omega)]
    ring
  · intro l
    rw [initialGridPoly,ite_eq_left (by rw [pow9]; omega),initialGridPoly,ite_eq_right (by rw [pow8]; omega),
        show 513-z-2^8=257-z by rw [pow8]; omega,momentX]
    ring

theorem pair_grid_prefix_weight {k a u v z : ℕ}
    (hka : (a=0 ∧ 60≤k) ∨ (a=2 ∧ 62≤k)) (h : u+v≤2)
    {H : ℚ⟦X⟧} (hH : CoeffNN H) (hE : SmoothNN (differentialE (2*(k:ℚ)) H)) :
    let P : ℚ⟦X⟧ := X^u*(1-X)^v
    phi k (2*k-a) (H*(P*initialGridPoly 8 z))≤
      pairGridCdf a 8 u v z*phi k (2*k-a) (H*P) := by
  let P : ℚ⟦X⟧ := X^u*(1-X)^v
  have hk : 60≤k := by rcases hka with ⟨_,h'⟩|⟨_,h'⟩ <;> omega
  have ha : a≤2 := by rcases hka with ⟨rfl,_⟩|⟨rfl,_⟩ <;> omega
  have split (f : ℚ⟦X⟧) :
      phi k (2*k-a) (H*(P*f))=phi (k-u) (2*k-a-u-v) (H*f) := by
    have Q := HTTrees.phi_pow_prefix (H*f) k (k-a) (i:=u) (j:=v) (by omega) (by omega)
    rw [show k+(k-a)=2*k-a by omega,quotaWeight,show k-u+(k-a-v)=2*k-a-u-v by omega] at Q
    rw [show H*(P*f)=P*(H*f) by ring]
    exact Q
  have E := split (1:ℚ⟦X⟧)
  rw [mul_one,mul_one] at E
  change _≤pairGridCdf a 8 u v z*phi k (2*k-a) (H*P)
  rw [split,E]
  exact pair_grid_conditional_envelope hka hH hE 8 u v z (by omega)

theorem pair_grid_lower_half_envelope {k z : ℕ} (hk : 60≤k) (hz : 1≤z) (hz' : z≤256)
    {H : ℚ⟦X⟧} (hH : CoeffNN H) (hE : SmoothNN (differentialE (2*(k:ℚ)) H)) :
    phi k (2*k) (H*initialGridPoly 10 (512+z))≤
      phi k (2*k) (H*X)+pairGridU false z*phi k (2*k) (H*momentX) ∧
    phi k (2*k) (H*initialGridPoly 10 (768+z))≤
      phi k (2*k) (H*(2*X-X^2))+pairGridU true z*phi k (2*k) (H*(1-X)^2) := by
  have E := pair_grid_block_poly hz hz'
  have A := pair_grid_prefix_weight (k:=k) (a:=0) (u:=1) (v:=1) (z:=z)
    (Or.inl ⟨rfl,hk⟩) (by decide) hH hE
  have B := pair_grid_prefix_weight (k:=k) (a:=0) (u:=0) (v:=2) (z:=z)
    (Or.inl ⟨rfl,hk⟩) (by decide) hH hE
  simp only [pow_one,pow_zero,one_mul,Nat.sub_zero] at A B
  rw [← momentX] at A
  exact ⟨by rw [E.1,mul_add,phi_add]; exact add_le_add le_rfl A,
    by rw [E.2.1,mul_add,phi_add]; exact add_le_add le_rfl B⟩

theorem pair_grid_upper_half_envelope {k z : ℕ} (hk : 62≤k) (hz : 1≤z) (hz' : z≤256)
    {H : ℚ⟦X⟧} (hH : CoeffNN H) (hE : SmoothNN (differentialE (2*(k:ℚ)) H)) :
    (2 < z →
      phi k (2*k-2) (H*initialGridPoly 10 (513-z))≤
        phi k (2*k-2) (H*X)-pairGridV false z*phi k (2*k-2) (H*momentX)) ∧
    phi k (2*k-2) (H*initialGridPoly 10 (257-z))≤
      (1-pairGridV true z)*phi k (2*k-2) (H*X^2) := by
  have E := pair_grid_block_poly hz hz'
  have A := pair_grid_prefix_weight (k:=k) (a:=2) (u:=1) (v:=1) (z:=257-z)
    (Or.inr ⟨rfl,hk⟩) (by decide) hH hE
  have B := pair_grid_prefix_weight (k:=k) (a:=2) (u:=2) (v:=0) (z:=257-z)
    (Or.inr ⟨rfl,hk⟩) (by decide) hH hE
  simp only [pow_one,pow_zero,mul_one] at A B
  rw [← momentX] at A
  have X : phi k (2*k-2) (H*momentX)=phi k (2*k-2) (H*X)-phi k (2*k-2) (H*X^2) := by
    rw [show H*momentX=H*X-H*X^2 by rw [momentX]; ring,phi_sub]
  have Z : min 256 (257-z)=257-z := min_eq_right (by omega)
  constructor
  · intro h
    rw [E.2.2.2 h,mul_add,phi_add,pairGridV,ite_eq_right Bool.false_ne_true,Z]
    linarith only [A,X]
  · rw [E.2.2.1,pairGridV,ite_eq_left rfl,Z,sub_sub_cancel]
    exact B

#print axioms pair_grid_lower_half_envelope
#print axioms pair_grid_upper_half_envelope

end HTTrees.Exterior
