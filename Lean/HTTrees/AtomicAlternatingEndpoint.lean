module

public import HTTrees.ExteriorAtomicTelescope

@[expose] public section

namespace HTTrees.ForestAnalytic

open PowerSeries
open scoped PowerSeries

noncomputable def momentR₀ : ℚ⟦X⟧ := X*(1-momentX)⁻¹
noncomputable def momentT₀ : ℚ⟦X⟧ := X*momentR₀

theorem momentR₀_mul_one_sub : momentR₀*(1-momentX)=X := by
  rw [momentR₀,mul_assoc,PowerSeries.inv_mul_cancel _ (by simp [momentX]),mul_one]

theorem momentR₀_rec : momentR₀=X+momentX*momentR₀ := by
  have H := momentR₀_mul_one_sub
  rw [mul_sub,mul_one,mul_comm momentR₀ momentX] at H
  exact eq_add_of_sub_eq H

theorem momentF_eq_endpoint : momentF=X*momentR₀+(1-X)*momentT₀ := by
  unfold momentF momentT₀ momentR₀ momentG
  ring

theorem momentF_eq_tails : momentF=momentT₀+(1-X)*momentT₀ := by
  rw [momentF_eq_endpoint,momentT₀]

theorem momentR₀_coeff_zero : coeff 0 momentR₀=0 := coeff_zero_X_mul _

theorem momentR₀_coeff_one : coeff 1 momentR₀=1 := by
  have E := congrArg (coeff (R:=ℚ) 1) momentR₀_rec
  rw [map_add,coeff_X,momentX,mul_assoc,coeff_succ_X_mul,coeff_zero_eq_constantCoeff,
    map_mul,map_sub,map_one,constantCoeff_X,sub_zero,← coeff_zero_eq_constantCoeff,
    momentR₀_coeff_zero,mul_zero,add_zero] at E
  simpa using E

theorem atomicQuotaMass_left_no_failures (H : ℚ⟦X⟧) (p : ℕ) {s : ℚ} (hs : s ≤ 1) :
    atomicQuotaMass H (p+1) 0 (s/2)=atomicQuotaMass H p 0 s := by
  unfold atomicQuotaMass
  rw [Finset.sum_range_succ (n:=p+1)]
  have he : ¬1 ≤ (2:ℚ)^0*(s/2) := by rw [pow_zero,one_mul]; linarith
  rw [Nat.sub_self,atomicQuotaLayer,ite_eq_right he,mul_zero,add_zero]
  apply Finset.sum_congr rfl
  intro i hi
  rw [show p+1-i=(p-i)+1 by have := Finset.mem_range.mp hi; omega,atomicQuotaLayer,atomicQuotaLayer,
    pow_succ,show (2:ℚ)^(p-i)*2*(s/2)=2^(p-i)*s by ring]

theorem atomicQuotaMass_left_all (H : ℚ⟦X⟧) (p q : ℕ) {s : ℚ} (hs : s ≤ 1) :
    atomicQuotaMass H (p+1) q (s/2)=atomicQuotaMass H p q s := by
  cases q with
  | zero => exact atomicQuotaMass_left_no_failures H p hs
  | succ q => exact atomicQuotaMass_left_rescale H p q hs

theorem atomicQuotaMass_twoThirds_eq_phi (H : ℚ⟦X⟧) {p q : ℕ} (h : p ≤ q+1) :
    atomicQuotaMass H p q (2/3)=phi p (p+q) (momentR₀*H) := by
  induction p generalizing q with
  | zero =>
    rw [atomicQuotaMass_zero_success]
    norm_num [phi,coeff_zero_eq_constantCoeff,momentR₀]
  | succ p ih =>
    cases q with
    | zero =>
      have hp : p=0 := by omega
      subst p
      have E : atomicQuotaMass H 1 0 (2/3)=coeff 0 H := by
        norm_num [atomicQuotaMass,Finset.sum_range_succ,atomicQuotaLayer]
      have E₀ : coeff 0 (momentR₀*H)=0 := by
        rw [coeff_zero_eq_constantCoeff,map_mul,← coeff_zero_eq_constantCoeff,momentR₀_coeff_zero,zero_mul]
      have E₁ : coeff 1 (momentR₀*H)=coeff 0 H := by
        have E' := PowerSeries.coeff_one_mul momentR₀ H
        simpa [momentR₀_coeff_one,← coeff_zero_eq_constantCoeff,momentR₀_coeff_zero] using E'
      rw [E]
      norm_num [phi,Finset.sum_range_succ,E₀,E₁]
    | succ q =>
      rw [show (2/3:ℚ)=(1+(1/3))/2 by norm_num,atomicQuotaMass_right_rescale H p q (by norm_num),
        show (1/3:ℚ)=(2/3)/2 by norm_num,atomicQuotaMass_left_all H p q (by norm_num),ih (by omega)]
      conv_rhs => rw [momentR₀_rec,add_mul,phi_add,show p+1+(q+1)=p+(q+1)+1 by omega,phi_X_mul]
      congr 1
      rw [momentX,mul_assoc (X*(1-X)) momentR₀ H,show p+(q+1)+1=p+1+(q+1) by omega]
      symm
      have E := HTTrees.phi_pow_prefix (momentR₀*H) (p+1) (q+1) (i:=1) (j:=1) (by omega) (by omega)
      rwa [pow_one,pow_one,Nat.add_sub_cancel,Nat.add_sub_cancel] at E

theorem atomicQuotaMass_third_eq_phi (H : ℚ⟦X⟧) {p q : ℕ} (h : p ≤ q+2) :
    atomicQuotaMass H p q (1/3)=phi p (p+q) (momentT₀*H) := by
  cases p with
  | zero => rw [atomicQuotaMass_zero_success]; norm_num [phi,coeff_zero_eq_constantCoeff,momentT₀]
  | succ p =>
    rw [show (1/3:ℚ)=(2/3)/2 by norm_num,atomicQuotaMass_left_all H p q (by norm_num),
      atomicQuotaMass_twoThirds_eq_phi H (by omega),momentT₀,mul_assoc,
      show p+1+q=p+q+1 by omega,phi_X_mul]

#print axioms atomicQuotaMass_twoThirds_eq_phi
#print axioms atomicQuotaMass_third_eq_phi

end HTTrees.ForestAnalytic

namespace HTTrees.Exterior

open PowerSeries ForestAnalytic
open scoped PowerSeries

theorem numeratorAtomicMass_twoThirds_eq_coeff (Q : ℚ⟦X⟧) {p q : ℕ} (h : p ≤ q+1) :
    numeratorAtomicMass Q p q (2/3)=coeff p (momentSubst momentR₀*Q) := by
  rw [numeratorAtomicMass,atomicQuotaMass_twoThirds_eq_phi _ h,phi_eq_subst_coeff (by omega : p ≤ p+q),
    map_mul momentSubst,mul_left_comm,numeratorNormalize_subst]

theorem numeratorAtomicMass_third_eq_coeff (Q : ℚ⟦X⟧) {p q : ℕ} (h : p ≤ q+2) :
    numeratorAtomicMass Q p q (1/3)=coeff p (momentSubst momentT₀*Q) := by
  rw [numeratorAtomicMass,atomicQuotaMass_third_eq_phi _ h,phi_eq_subst_coeff (by omega : p ≤ p+q),
    map_mul momentSubst,mul_left_comm,numeratorNormalize_subst]

#print axioms numeratorAtomicMass_twoThirds_eq_coeff
#print axioms numeratorAtomicMass_third_eq_coeff

end HTTrees.Exterior
