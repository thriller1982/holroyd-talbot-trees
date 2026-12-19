module

public import HTTrees.AtomicSingleVertexTemplate
public import HTTrees.ForestShiftedCoefficientCompare

@[expose] public section

namespace HTTrees.ForestAnalytic

open PowerSeries
open scoped PowerSeries

/-- Binary digits of a left-prefix cut. Zero follows a success and
one admits that branch before following a failure. -/
def singleDyadicRat : List Bool → ℚ
  | [] => 0
  | false::w => singleDyadicRat w/2
  | true::w => (1+singleDyadicRat w)/2

noncomputable def singleDyadicPoly : List Bool → ℚ⟦X⟧
  | [] => 0
  | false::w => X*singleDyadicPoly w
  | true::w => X+(1-X)*singleDyadicPoly w

theorem single_dyadic_rat_range (w : List Bool) : 0≤singleDyadicRat w ∧ singleDyadicRat w≤1 := by
  induction w with
  | nil => norm_num [singleDyadicRat]
  | cons a w ih => cases a <;> simp only [singleDyadicRat] <;> constructor <;> linarith only [ih.1,ih.2]

theorem single_dyadic_mass_eq_phi (H : ℚ⟦X⟧) (w : List Bool) {K B : ℕ}
    (hk : w.length≤K) (hb : w.length≤B) :
    atomicQuotaMass H K B (singleDyadicRat w)=phi K (K+B) (H*singleDyadicPoly w) := by
  induction w generalizing K B with
  | nil => simp [singleDyadicRat,singleDyadicPoly,atomicQuotaMass_zero,phi]
  | cons a w ih =>
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show K≠0 by simp at hk; omega)
    obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show B≠0 by simp at hb; omega)
    obtain ⟨R0,R1⟩ := single_dyadic_rat_range w
    have Hk : w.length≤k := by simp at hk; omega
    have Hb : w.length≤b := by simp at hb; omega
    have M0 : phi (k+1) (k+1+(b+1)) (H*(X*singleDyadicPoly w))=
        phi k (k+(b+1)) (H*singleDyadicPoly w) := by
      rw [show H*(X*singleDyadicPoly w)=X*(H*singleDyadicPoly w) by ring,
        show k+1+(b+1)=k+(b+1)+1 by omega,phi_X_mul]
    have M1 : phi (k+1) (k+1+(b+1)) (H*((1-X)*singleDyadicPoly w))=
        phi (k+1) (k+1+b) (H*singleDyadicPoly w) := by
      rw [show H*((1-X)*singleDyadicPoly w)=(1-X)*(H*singleDyadicPoly w) by ring,
        show k+1+(b+1)=k+1+b+1 by omega,phi_pascal (by omega)]
    have M2 : phi (k+1) (k+1+(b+1)) (H*X)=quotaWeight H k (b+1) := by
      rw [mul_comm H X,show k+1+(b+1)=k+(b+1)+1 by omega,phi_X_mul,quotaWeight]
    cases a
    · simp only [singleDyadicRat,singleDyadicPoly]
      rw [atomicQuotaMass_rec,if_pos (by linarith),show 2*(singleDyadicRat w/2)=singleDyadicRat w by ring,
        ih Hk (by omega),M0]
    · simp only [singleDyadicRat,singleDyadicPoly]
      rw [mul_add,phi_add,M2,M1,← ih (by omega) Hb,atomicQuotaMass_rec]
      by_cases W : singleDyadicRat w=0
      · rw [W,if_pos (by norm_num),show (2:ℚ)*((1+0)/2)=1 by norm_num,
          atomicQuotaMass_one,atomicQuotaMass_zero,add_zero]
      · rw [if_neg (by have P := lt_of_le_of_ne R0 (Ne.symm W); linarith),
          show 2*((1+singleDyadicRat w)/2)-1=singleDyadicRat w by ring]

noncomputable def singleCutL : ℚ⟦X⟧ :=
  X*(1+momentX)+X^2*momentX^2*(1+momentX)

noncomputable def singleCutG : ℚ⟦X⟧ :=
  X*(1+momentX)+momentX^2*(1+momentX*(2-X))

theorem single_dyadic_165 (H : ℚ⟦X⟧) {K B : ℕ} (hk : 8≤K) (hb : 8≤B) :
    atomicQuotaMass H K B (165/256)=phi K (K+B) (H*singleCutL) := by
  let w : List Bool := [true,false,true,false,false,true,false,true]
  have E := single_dyadic_mass_eq_phi H w (by simpa [w] using hk) (by simpa [w] using hb)
  have R : singleDyadicRat w=(165/256:ℚ) := by norm_num [w,singleDyadicRat]
  have P : singleDyadicPoly w=singleCutL := by
    simp only [w,singleDyadicPoly,singleCutL,momentX]; ring
  rwa [R,P] at E

theorem single_dyadic_91 (H : ℚ⟦X⟧) {K B : ℕ} (hk : 8≤K) (hb : 8≤B) :
    atomicQuotaMass H K B (91/256)=phi K (K+B) (H*(X*singleCutG)) := by
  let w : List Bool := [false,true,false,true,true,false,true,true]
  have E := single_dyadic_mass_eq_phi H w (by simpa [w] using hk) (by simpa [w] using hb)
  have R : singleDyadicRat w=(91/256:ℚ) := by norm_num [w,singleDyadicRat]
  have P : singleDyadicPoly w=X*singleCutG := by
    simp only [w,singleDyadicPoly,singleCutG,momentX]; ring
  rwa [R,P] at E

#print axioms single_dyadic_165
#print axioms single_dyadic_91

end HTTrees.ForestAnalytic
