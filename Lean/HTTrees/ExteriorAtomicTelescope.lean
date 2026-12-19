module

public import HTTrees.AtomicAlternatingCuts
public import HTTrees.ExteriorAtomicCentral
public import HTTrees.TransitionTelescope
public import HTTrees.ExteriorAtomicPostorder

@[expose] public section

namespace HTTrees.Exterior

open ExactCover PowerSeries ForestAnalytic
open scoped PowerSeries

theorem momentSubst_ratioSubstQ (Q : ℚ⟦X⟧) : momentSubst (ratioSubstQ Q)=Q := by
  let hs : HasSubst ratio := HasSubst.of_constantCoeff_zero' (by simp [ratio])
  simp only [momentSubst,ratioSubstQ,coe_substAlgHom]
  rw [subst_comp_subst_apply hs toZ_hasSubst]
  have E : subst ForestAnalytic.toZ ratio = X := by simpa only [momentSubst,coe_substAlgHom] using momentSubst_ratio
  rw [E,X_subst]

theorem numeratorNormalize_subst (m : ℕ) (Q : ℚ⟦X⟧) :
    (1+X)^m*momentSubst (numeratorNormalize m Q)=Q := by
  rw [numeratorNormalize,map_mul momentSubst,map_pow momentSubst,map_sub momentSubst,
    map_one momentSubst,momentSubst_X,momentSubst_ratioSubstQ,← mul_assoc,← mul_pow,
    mul_sub,mul_one,toZ_cancel,add_sub_cancel_right,one_pow,one_mul]

theorem numerator_quota_weight_prefix (Q : ℚ⟦X⟧) {p q i j : ℕ} (hi : i≤p) (hj : j≤q) :
    quotaWeight (numeratorNormalize (p+q) Q) (p-i) (q-j) =
      coeff p (ForestAnalytic.toZ^i*(geom (-1))^j*Q) := by
  rw [← phi_pow_prefix (numeratorNormalize (p+q) Q) p q hi hj,
    phi_eq_subst_coeff (Nat.le_add_right p q)]
  have E : (1-ForestAnalytic.toZ : ℚ⟦X⟧) = geom (-1) := by
    calc
      _ = ((1+X)*geom (-1))*(1-ForestAnalytic.toZ) := by rw [one_add_X_mul_geom_neg,one_mul]
      _ = geom (-1)*((1+X)*(1-ForestAnalytic.toZ)) := by ring
      _ = _ := by rw [mul_sub,mul_one,toZ_cancel,add_sub_cancel_right,mul_one]
  simp only [map_mul momentSubst,map_pow momentSubst,map_sub momentSubst,map_one momentSubst,momentSubst_X,E]
  congr 1
  calc
    _ = ForestAnalytic.toZ^i*(geom (-1))^j*((1+X)^(p+q)*momentSubst (numeratorNormalize (p+q) Q)) := by ring
    _ = _ := by rw [numeratorNormalize_subst]

theorem numerator_quota_weight (Q : ℚ⟦X⟧) (p q : ℕ) :
    quotaWeight (numeratorNormalize (p+q) Q) p q = coeff p Q := by
  simpa using numerator_quota_weight_prefix Q (p:=p) (q:=q) (i:=0) (j:=0) (by omega) (by omega)

theorem coeff_mul_raw_X (Q : ℚ⟦X⟧) (k : ℕ) :
    coeff (k+1) (X*Q) = coeff k Q := coeff_succ_X_mul _ _

noncomputable def alternatingRawWeight := ForestAnalytic.toZ * geom (-1)

theorem momentSubst_momentX : momentSubst momentX = alternatingRawWeight := by
  have E : (1-ForestAnalytic.toZ : ℚ⟦X⟧) = geom (-1) := by
    calc
      _ = ((1+X)*geom (-1))*(1-ForestAnalytic.toZ) := by rw [one_add_X_mul_geom_neg,one_mul]
      _ = geom (-1)*((1+X)*(1-ForestAnalytic.toZ)) := by ring
      _ = _ := by rw [mul_sub,mul_one,toZ_cancel,add_sub_cancel_right,mul_one]
  rw [momentX,map_mul momentSubst,map_sub momentSubst,map_one momentSubst,momentSubst_X,E]
  rfl

theorem numeratorAtomicMass_alternating_last_quarter (Q : ℚ⟦X⟧) {p q d : ℕ}
    (hp : d<p) (hq : d+2≤q) :
    numeratorAtomicMass Q p q (alternatingCut d 1) -
      numeratorAtomicMass Q p q (alternatingCut (d+1) 1) =
      coeff p (alternatingRawWeight^d * geom (-1)^2 * Q) := by
  rw [alternatingCut_succ_inner,show (2+(1:ℚ))/4=3/4 by norm_num]
  unfold numeratorAtomicMass
  rw [atomicQuotaMass_alternating_sub _ p q d (by norm_num) (by norm_num) hp.le (by omega)]
  have E := atomicQuotaMass_threeQuarters_loss (numeratorNormalize (p+q) Q) (p-d-1) (q-d-2)
  rw [show p-d-1+1=p-d by omega,show q-d-2+2=q-d by omega,
    show q-d-2=q-(d+2) by omega] at E
  rw [E,numerator_quota_weight_prefix Q (i:=d) (j:=d+2) hp.le hq]
  simp only [alternatingRawWeight,mul_pow,pow_add]
  ring_nf

theorem numeratorAtomicMass_alternating_first_half (Q : ℚ⟦X⟧) {p q d : ℕ}
    (hp : d<p) (hq : d<q) :
    numeratorAtomicMass Q p q (alternatingCut (d+1) 0) -
      numeratorAtomicMass Q p q (alternatingCut d 0) =
      coeff p (alternatingRawWeight^d * ForestAnalytic.toZ * Q) := by
  rw [alternatingCut_succ_inner,show (2+(0:ℚ))/4=1/2 by norm_num]
  unfold numeratorAtomicMass
  rw [atomicQuotaMass_alternating_sub _ p q d (by norm_num) (by norm_num) hp.le hq,
    atomicQuotaMass_zero,sub_zero]
  have E := atomicQuotaMass_half (numeratorNormalize (p+q) Q) (p-d-1) (q-d-1)
  rw [show p-d-1+1=p-d by omega,show q-d-1+1=q-d by omega,
    show p-d-1=p-(d+1) by omega] at E
  rw [E,numerator_quota_weight_prefix Q (i:=d+1) (j:=d) (by omega) hq.le]
  simp only [alternatingRawWeight,mul_pow,pow_succ]
  ring_nf

theorem numeratorAtomicMass_alternating_compl_quarter (Q : ℚ⟦X⟧) {p q d : ℕ}
    (hp : d+2≤p) (hq : d<q) :
    numeratorAtomicMass Q p q (1-alternatingCut (d+1) 1) -
      numeratorAtomicMass Q p q (1-alternatingCut d 1) =
      coeff p (alternatingRawWeight^d * ForestAnalytic.toZ^2 * Q) := by
  rw [alternatingCut_succ_inner,show (2+(1:ℚ))/4=3/4 by norm_num]
  unfold numeratorAtomicMass
  rw [atomicQuotaMass_alternating_compl_sub _ p q d (by norm_num) (by norm_num) (by omega) hq.le,
    show 1-(3/4:ℚ)=1/4 by norm_num,sub_self,atomicQuotaMass_zero,sub_zero]
  have E := atomicQuotaMass_quarter (numeratorNormalize (p+q) Q) (p-d-2) (q-d-1)
  rw [show p-d-2+2=p-d by omega,show q-d-1+1=q-d by omega,
    show p-d-2=p-(d+2) by omega] at E
  rw [E,numerator_quota_weight_prefix Q (i:=d+2) (j:=d) hp hq.le]
  simp only [alternatingRawWeight,mul_pow,pow_add]
  ring_nf

namespace CentralNumerators

variable (N : CentralNumerators) (k : ℕ)

noncomputable def U (d : ℕ) :=
  N.A k (alternatingCut d 1)+N.D k (1-alternatingCut d 1)

noncomputable def V (d : ℕ) := N.C k (alternatingCut d 0)

noncomputable def G (d : ℕ) :=
  N.B k (alternatingCut d 1)+N.B k (1-alternatingCut d 1)

theorem G_at_left (d : ℕ) (hd : d≤k) :
    N.G k d = N.B k (alternatingCut d 0)+N.B k (1-alternatingCut d 0) := by
  let Q := numeratorNormalize (k+1+(k+1)) N.link
  have E := atomicQuotaMass_alternating_sub Q (k+1) (k+1) d
    (s:=1) (t:=0) (by norm_num) (by norm_num) (by omega) (by omega)
  have E' := atomicQuotaMass_alternating_compl_sub Q (k+1) (k+1) d
    (s:=0) (t:=1) (by norm_num) (by norm_num) (by omega) (by omega)
  rw [sub_zero,sub_self] at E'
  unfold G B numeratorAtomicMass
  dsimp only [Q] at E E'
  linarith only [E,E']

theorem U_step {d : ℕ} (hd : d<k) :
    N.U k (d+1)-N.U k d =
      coeff (k+2) (alternatingRawWeight^(d+1)*X^2*N.branches) := by
  have HA := numeratorAtomicMass_alternating_last_quarter N.link (p:=k) (q:=k+2)
    (d:=d) (by omega) (by omega)
  have HD := numeratorAtomicMass_alternating_compl_quarter N.link (p:=k+2) (q:=k)
    (d:=d) (by omega) (by omega)
  have HC := numeratorAtomicMass_alternating_compl_quarter N.branches (p:=k+1) (q:=k+1)
    (d:=d) (by omega) (by omega)
  have Hcancel : coeff (k+2) (alternatingRawWeight^d*ForestAnalytic.toZ^2*N.link) =
      coeff k (alternatingRawWeight^d*geom (-1)^2*N.link) := by
    rw [show alternatingRawWeight^d*ForestAnalytic.toZ^2*N.link =
      X^2*(alternatingRawWeight^d*geom (-1)^2*N.link) by rw [ForestAnalytic.toZ]; ring,coeff_X_pow_mul',ite_eq_left (by omega)]
    rfl
  have Hremain : coeff (k+2) (alternatingRawWeight^(d+1)*X^2*N.branches) =
      coeff (k+1) (alternatingRawWeight^d*ForestAnalytic.toZ^2*N.branches) := by
    rw [show alternatingRawWeight^(d+1)*X^2*N.branches =
      X*(alternatingRawWeight^d*ForestAnalytic.toZ^2*N.branches) by rw [pow_succ,alternatingRawWeight,ForestAnalytic.toZ]; ring,
      coeff_succ_X_mul]
  rw [Hcancel] at HD
  rw [Hremain]
  unfold U A D
  linear_combination HD+HC-HA

theorem V_step {d : ℕ} (hd : d<k) :
    N.V k (d+1)-N.V k d =
      coeff (k+2) (alternatingRawWeight^d*ForestAnalytic.toZ*X^2*N.branches) := by
  unfold V C
  rw [numeratorAtomicMass_alternating_first_half N.branches (by omega) (by omega),
    show alternatingRawWeight^d*ForestAnalytic.toZ*X^2*N.branches =
      X^2*(alternatingRawWeight^d*ForestAnalytic.toZ*N.branches) by ring,
    coeff_X_pow_mul',ite_eq_left (by omega)]
  rfl

theorem G_step {d : ℕ} (hd : d<k) :
    N.G k (d+1)-N.G k d =
      -coeff (k+2) (alternatingRawWeight^d*(geom (-1)^2-ForestAnalytic.toZ^2)*X*N.link) := by
  have HB := numeratorAtomicMass_alternating_last_quarter N.link (p:=k+1) (q:=k+1)
    (d:=d) (by omega) (by omega)
  have HB' := numeratorAtomicMass_alternating_compl_quarter N.link (p:=k+1) (q:=k+1)
    (d:=d) (by omega) (by omega)
  rw [show alternatingRawWeight^d*(geom (-1)^2-ForestAnalytic.toZ^2)*X*N.link =
    X*(alternatingRawWeight^d*geom (-1)^2*N.link-alternatingRawWeight^d*ForestAnalytic.toZ^2*N.link) by ring,
    coeff_succ_X_mul,map_sub]
  unfold G B
  linear_combination HB'-HB

theorem UVG_base :
    N.U k 0+N.V k 0+N.G k 0 =
      coeff (k+2) (X^2*N.link+X*N.link) := by
  simp only [U,V,G,A,B,C,D,alternatingCut,numeratorAtomicMass,sub_self,
    atomicQuotaMass_one,atomicQuotaMass_zero,add_zero,numerator_quota_weight,map_add,
    coeff_X_pow_mul',ite_eq_left (show 2≤k+2 by omega),coeff_succ_X_mul]
  rfl

theorem telescope_raw {Z B : ℚ⟦X⟧}
    (hB : X^2*N.link+X*N.link=B)
    (hBq : X*N.link=geom (-1)*B)
    (hC : X^2*N.branches=ForestAnalytic.toZ*Z-B) {d : ℕ} (hd : d≤k) :
    N.U k d+N.V k d+N.G k d =
      coeff (k+2) ((1-alternatingRawWeight^d)*(Z*momentSubst momentF)+alternatingRawWeight^d*B) := by
  let t := ForestAnalytic.toZ
  let q : ℚ⟦X⟧ := geom (-1)
  let w := alternatingRawWeight
  have E : q = 1-t := by
    change geom (-1) = 1-ForestAnalytic.toZ
    symm
    calc
      _ = ((1+X)*geom (-1))*(1-ForestAnalytic.toZ) := by rw [one_add_X_mul_geom_neg,one_mul]
      _ = geom (-1)*((1+X)*(1-ForestAnalytic.toZ)) := by ring
      _ = _ := by rw [mul_sub,mul_one,toZ_cancel,add_sub_cancel_right,mul_one]
  change X*N.link=q*B at hBq
  change X^2*N.branches=t*Z-B at hC
  have HW : w=t*q := rfl
  have HF : momentSubst momentF*(1-w)=momentSubst momentG := by
    have H := congrArg momentSubst momentF_mul_one_sub
    simpa only [map_mul,map_sub,map_one,momentSubst_momentX] using H
  have HG : momentSubst momentG=(2-t)*t^2 := by
    simp only [momentG,map_mul,map_sub,map_ofNat,map_pow,momentSubst_X,t]
  have HE (d : ℕ) :
      ((1-w^(d+1))*(Z*momentSubst momentF)+w^(d+1)*B)-
        ((1-w^d)*(Z*momentSubst momentF)+w^d*B) =
      w^(d+1)*(X^2*N.branches)+w^d*t*(X^2*N.branches)-w^d*(q^2-t^2)*(X*N.link) := by
    rw [hBq,hC]
    calc
      _ = w^d*(Z*(momentSubst momentF*(1-w))+(w-1)*B) := by rw [pow_succ]; ring
      _ = _ := by rw [HF,HG,pow_succ,E,HW,E]; ring
  induction d with
  | zero => simpa only [pow_zero,sub_self,zero_mul,one_mul,zero_add,hB] using N.UVG_base k
  | succ d ih =>
    have H := congrArg (coeff (R:=ℚ) (k+2)) (HE d)
    simp only [map_sub,map_add] at H
    have HU := N.U_step k (d:=d) (by omega)
    have HV := N.V_step k (d:=d) (by omega)
    have HG' := N.G_step k (d:=d) (by omega)
    dsimp only [w,t,q] at H
    simp only [map_add,mul_assoc] at HU HV HG' H ih ⊢
    change N.U k (d+1)+N.V k (d+1)+N.G k (d+1) = _ 
    linear_combination HU+HV+HG'+ih (by omega)-H

end CentralNumerators

variable {V : Type*} [LinearOrder V] [Fintype V]

theorem forest_atomic_transition_t10 (G : SimpleGraph V) {D : Finset V} {v : V}
    (hv : v∈D) (l : List V) (hl : l.Nodup) (hH : ∀ u∈l,u∈D.erase v)
    (hJ : D.erase v \ l.toFinset=outsideClosed G D v) (N : CentralNumerators)
    (hLink : N.link=geom (-1)*independenceSeries G (outsideClosed G D v) X)
    (hBranch : N.branches=geom (-1)*((branchDeletingDomains G (D.erase v) l).map
      (fun E => independenceSeries G E X)).sum) {k d : ℕ} (hd : d≤k) :
    N.U k d+N.V k d+N.G k d =
      momentL G D (k+2) ((1-momentX^d)*momentF)+
        momentL G (outsideClosed G D v) (k+1) (momentX^d) := by
  let Z := independenceSeries G D (X : ℚ⟦X⟧)
  let ZJ := independenceSeries G (outsideClosed G D v) (X : ℚ⟦X⟧)
  let ZB := ((branchDeletingDomains G (D.erase v) l).map (fun E => independenceSeries G E (X : ℚ⟦X⟧))).sum
  let B := X*ZJ
  have HH : Z=ZJ+X*ZJ+X*ZB := by
    dsimp only [Z,ZJ,ZB]
    rw [independenceSeries_delete G D hv X,rat_independenceSeries_branch_split l hl hH hJ]
    ring
  have HB : X^2*N.link+X*N.link=B := by
    rw [hLink]
    change X^2*(geom (-1)*ZJ)+X*(geom (-1)*ZJ)=X*ZJ
    calc
      _ = X*(((1+X)*geom (-1))*ZJ) := by ring
      _ = _ := by rw [one_add_X_mul_geom_neg,one_mul]
  have Hq : X*N.link=geom (-1)*B := by rw [hLink]; change X*(geom (-1)*ZJ)=geom (-1)*(X*ZJ); ring
  have HC : X^2*N.branches=ForestAnalytic.toZ*Z-B := by
    change X^2*N.branches=ForestAnalytic.toZ*Z-X*ZJ
    rw [HH,hBranch,ForestAnalytic.toZ]
    change X^2*(geom (-1)*ZB) = X*geom (-1)*(ZJ+X*ZJ+X*ZB)-X*ZJ
    calc
      _ = X*(((1+X)*geom (-1))*ZJ)+X*geom (-1)*(X*ZB)-X*ZJ := by rw [one_add_X_mul_geom_neg]; ring
      _ = _ := by ring
  rw [N.telescope_raw k HB Hq HC hd,map_add]
  have E : momentSubst ((1-momentX^d)*momentF) = (1-alternatingRawWeight^d)*momentSubst momentF := by
    rw [map_mul,map_sub,map_one,map_pow,momentSubst_momentX]
  have E' : momentSubst (momentX^d)=alternatingRawWeight^d := by rw [map_pow,momentSubst_momentX]
  have EQ₁ : momentL G D (k+2) ((1-momentX^d)*momentF) =
      coeff (k+2) ((1-alternatingRawWeight^d)*(Z*momentSubst momentF)) := by
    change coeff (k+2) (Z*momentSubst ((1-momentX^d)*momentF)) = _
    rw [E]
    congr 1
    ring
  have EQ₂ : momentL G (outsideClosed G D v) (k+1) (momentX^d) =
      coeff (k+2) (alternatingRawWeight^d*B) := by
    change coeff (k+1) (ZJ*momentSubst (momentX^d)) = _
    rw [E',show alternatingRawWeight^d*B=X*(ZJ*alternatingRawWeight^d) by dsimp [B]; ring,coeff_succ_X_mul]
  rw [EQ₁,EQ₂]

#print axioms numeratorAtomicMass_alternating_last_quarter
#print axioms numeratorAtomicMass_alternating_first_half
#print axioms numeratorAtomicMass_alternating_compl_quarter
#print axioms CentralNumerators.U_step
#print axioms CentralNumerators.V_step
#print axioms CentralNumerators.G_step
#print axioms forest_atomic_transition_t10

end HTTrees.Exterior
