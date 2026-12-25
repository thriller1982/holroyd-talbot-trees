module

public import HTTrees.TreeDegreeDyadicCut

@[expose] public section

namespace HTTrees.Exterior

open ForestAnalytic PowerSeries
open scoped PowerSeries

/-- Polynomial for the initial i/2^d block, keeping the endpoints. -/
noncomputable def initialGridPoly : ℕ → ℕ → ℚ⟦X⟧
  | 0,i => if i=0 then 0 else 1
  | d+1,i => if i≤2^d then X*initialGridPoly d i else
      X+(1-X)*initialGridPoly d (i-2^d)

theorem initial_grid_mass_eq_phi (H : ℚ⟦X⟧) (d i : ℕ) {K B : ℕ}
    (hi : i≤2^d) (hk : d≤K) (hb : d≤B) :
    atomicQuotaMass H K B ((i:ℚ)/2^d)=phi K (K+B) (H*initialGridPoly d i) := by
  induction d generalizing i K B with
  | zero =>
    have i2 : i≤1 := by simpa using hi
    have I : i=0 ∨ i=1 := by omega
    rcases I with rfl|rfl
    · norm_num [initialGridPoly,atomicQuotaMass_zero,phi]
    · norm_num [initialGridPoly,atomicQuotaMass_one,quotaWeight]
  | succ d ih =>
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show K≠0 by omega)
    obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show B≠0 by omega)
    have D : (0:ℚ)<2^d := by positivity
    have M0 (f : ℚ⟦X⟧) : phi (k+1) (k+1+(b+1)) (H*(X*f))=
        phi k (k+(b+1)) (H*f) := by
      rw [show H*(X*f)=X*(H*f) by ring,show k+1+(b+1)=k+(b+1)+1 by omega,phi_X_mul]
    have M1 (f : ℚ⟦X⟧) : phi (k+1) (k+1+(b+1)) (H*((1-X)*f))=
        phi (k+1) (k+1+b) (H*f) := by
      rw [show H*((1-X)*f)=(1-X)*(H*f) by ring,show k+1+(b+1)=k+1+b+1 by omega,phi_pascal (by omega)]
    have M2 : phi (k+1) (k+1+(b+1)) (H*X)=quotaWeight H k (b+1) := by
      rw [mul_comm H X,show k+1+(b+1)=k+(b+1)+1 by omega,phi_X_mul,quotaWeight]
    rw [initialGridPoly,atomicQuotaMass_rec]
    by_cases h : i≤2^d
    · have hq : (i:ℚ)/2^(d+1)≤1/2 := by
        rw [pow_succ]
        apply (div_le_iff₀ (by positivity)).mpr
        have h' : (i:ℚ)≤2^d := by exact_mod_cast h
        linarith
      have Eq : 2*((i:ℚ)/2^(d+1))=(i:ℚ)/2^d := by rw [pow_succ]; field_simp
      rw [ite_eq_left h,ite_eq_left hq,Eq,ih i h (by omega) (by omega),M0]
    · have hq : ¬(i:ℚ)/2^(d+1)≤1/2 := by
        rw [pow_succ,div_le_iff₀ (by positivity)]
        have h' : (2:ℚ)^d < (i:ℚ) := by exact_mod_cast (lt_of_not_ge h)
        linarith
      have Eq : 2*((i:ℚ)/2^(d+1))-1=((i-2^d:ℕ):ℚ)/2^d := by
        rw [pow_succ,Nat.cast_sub (le_of_lt (lt_of_not_ge h)),Nat.cast_pow,Nat.cast_ofNat]
        field_simp
        <;> ring
      rw [pow_succ] at hi
      rw [ite_eq_right h,ite_eq_right hq,Eq,ih (i-2^d) (by omega) (by omega) (by omega),
        mul_add,phi_add,M2,M1]

#print axioms initial_grid_mass_eq_phi

end HTTrees.Exterior
