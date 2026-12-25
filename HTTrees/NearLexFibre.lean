module

public import HTTrees.ShiftedQuotaWeights

@[expose] public section

namespace HTTrees

open PowerSeries ForestAnalytic
open scoped PowerSeries

theorem shiftedPattern_as_image_missing_last {P : Finset (Finset ℕ)} {m q k : ℕ}
    (hdown : DownwardFaces P) (hshift : ShiftedFaces P) (hext : FacesExtendTo P m)
    {S : Finset ℕ} (hS : S ⊆ Finset.range q) (hk : S.card ≤ k)
    (hq : 0<q) (hlast : q-1∉S) (hm : q+(k-S.card) ≤ m+1) :
    shiftedPattern P q k S = (shiftedRank (shiftedTail P q) (k-S.card)).image (fun T => T ∪ S) := by
  classical
  have hS' : S ⊆ Finset.range (q-1) := by
    intro x hx
    have H := Finset.mem_range.mp (hS hx)
    exact Finset.mem_range.mpr (by
      have hh : x≠q-1 := fun e => hlast (e ▸ hx)
      omega)
  ext A
  simp only [shiftedPattern,shiftedRank,shiftedTail,Finset.mem_filter,Finset.mem_image]
  constructor
  · rintro ⟨⟨hA,hAc⟩,hpre⟩
    let T := A \ Finset.range q
    have htail : Disjoint T (Finset.range q) := Finset.disjoint_sdiff.symm
    have ht : T ∪ S = A := by
      rw [← hpre]
      exact Finset.sdiff_union_inter A (Finset.range q)
    have hTc : T.card = k-S.card := by
      have hh := Finset.card_sdiff_add_card_inter (s:=A) (t:=Finset.range q)
      rw [hpre,hAc] at hh
      change T.card+S.card=k at hh
      omega
    exact ⟨T,⟨⟨hdown A hA Finset.sdiff_subset,htail⟩,hTc⟩,ht⟩
  · rintro ⟨T,⟨⟨hT,htail⟩,hTc⟩,rfl⟩
    refine ⟨⟨tail_face_add_prefix hdown hshift hext hT (htail.mono_right (Finset.range_subset_range.mpr (by omega))) (by rw [hTc]; omega) hS',?_⟩,?_⟩
    · rw [Finset.card_union_of_disjoint (htail.mono_right hS),hTc]
      omega
    · rw [Finset.union_inter_distrib_right,Finset.disjoint_iff_inter_eq_empty.mp htail,
        Finset.inter_eq_left.mpr hS,Finset.empty_union]

/-- Every specified prefix pattern has exactly as many realizations
as the remaining rank in the tail. -/
theorem shiftedPattern_card_missing_last {P : Finset (Finset ℕ)} {m q k : ℕ}
    (hdown : DownwardFaces P) (hshift : ShiftedFaces P) (hext : FacesExtendTo P m)
    {S : Finset ℕ} (hS : S ⊆ Finset.range q) (hk : S.card ≤ k)
    (hq : 0<q) (hlast : q-1∉S) (hm : q+(k-S.card) ≤ m+1) :
    (shiftedPattern P q k S).card = (shiftedRank (shiftedTail P q) (k-S.card)).card := by
  classical
  rw [shiftedPattern_as_image_missing_last hdown hshift hext hS hk hq hlast hm]
  apply Finset.card_image_of_injOn
  intro T hT U hU h
  have H (A : Finset ℕ) (hA : A ∈ shiftedRank (shiftedTail P q) (k-S.card)) :
      (A ∪ S) \ Finset.range q = A := by
    have hAd : Disjoint A (Finset.range q) := (Finset.mem_filter.mp (Finset.mem_filter.mp hA).1).2
    rw [Finset.union_sdiff_distrib,Finset.sdiff_eq_self_of_disjoint hAd,
      Finset.sdiff_eq_empty_iff_subset.mpr hS,Finset.union_empty]
  exact (H T hT).symm.trans ((congrArg (fun A : Finset ℕ => A \ Finset.range q) h).trans (H U hU))

theorem coeff_shiftedTail_mul_one_add_one_short {P : Finset (Finset ℕ)} {m q k : ℕ}
    (hdown : DownwardFaces P) (hshift : ShiftedFaces P) (hext : FacesExtendTo P m)
    (hm : q+k ≤ m+1) :
    coeff k (shiftedFaceSeries P) =
      coeff k ((1+X)^q*shiftedFaceSeries (shiftedTail P q)) := by
  induction q generalizing k with
  | zero => simp [shiftedTail_zero]
  | succ q ih =>
    rw [ih (show q+k ≤ m+1 by omega),pow_succ,mul_assoc]
    exact coeff_congr_prefix_mul_left (fun i hi =>
      coeff_shiftedTail_step hdown hshift hext (show q+i ≤ m by omega))

theorem coeff_shiftedTail_divide_one_short {P : Finset (Finset ℕ)} {m q k : ℕ}
    (hdown : DownwardFaces P) (hshift : ShiftedFaces P) (hext : FacesExtendTo P m)
    (hm : q+k ≤ m+1) :
    coeff k (geom (-1)^q * shiftedFaceSeries P) =
      coeff k (shiftedFaceSeries (shiftedTail P q)) := by
  calc
    _ = coeff k (geom (-1)^q * ((1+X)^q * shiftedFaceSeries (shiftedTail P q))) :=
      coeff_congr_prefix_mul_left (fun i hi =>
        coeff_shiftedTail_mul_one_add_one_short hdown hshift hext (show q+i ≤ m+1 by omega))
    _ = _ := by
      rw [← mul_assoc,← mul_pow,mul_comm (geom (-1)),one_add_X_mul_geom_neg,one_pow,one_mul]

private theorem one_sub_toZ : 1-ForestAnalytic.toZ = geom (-1) := by
  have H : (1+X)*(1-ForestAnalytic.toZ) = 1 := by rw [mul_sub,mul_one,toZ_cancel,add_sub_cancel_right]
  calc
    _ = (geom (-1)*(1+X))*(1-ForestAnalytic.toZ) := by rw [mul_comm (geom (-1)),one_add_X_mul_geom_neg,one_mul]
    _ = _ := by rw [mul_assoc,H,mul_one]

/-- Prefix-pattern counts for shifted complexes with the extension
bound, in the coefficient form used in the paper. -/
theorem shiftedPattern_coefficient_missing_last {P : Finset (Finset ℕ)} {m q k : ℕ}
    (hdown : DownwardFaces P) (hshift : ShiftedFaces P) (hext : FacesExtendTo P m)
    {S : Finset ℕ} (hS : S ⊆ Finset.range q) (hk : S.card ≤ k)
    (hq : 0<q) (hlast : q-1∉S) (hm : q+(k-S.card) ≤ m+1) :
    ((shiftedPattern P q k S).card : ℚ) = coeff k
      (shiftedFaceSeries P * momentSubst (X^S.card*(1-X)^(q-S.card))) := by
  rw [shiftedPattern_card_missing_last hdown hshift hext hS hk hq hlast hm,← coeff_shiftedFaceSeries,
    ← coeff_shiftedTail_divide_one_short hdown hshift hext hm]
  have hSq : S.card ≤ q := by simpa using Finset.card_le_card hS
  have H : momentSubst (X^S.card*(1-X)^(q-S.card)) = X^S.card*geom (-1)^q := by
    rw [map_mul,map_pow,map_pow,map_sub,map_one,momentSubst_X,one_sub_toZ,ForestAnalytic.toZ,mul_pow,
      mul_assoc,← pow_add,Nat.add_sub_of_le hSq]
  rw [H,show shiftedFaceSeries P * (X^S.card*geom (-1)^q) =
    X^S.card*(geom (-1)^q*shiftedFaceSeries P) by ac_rfl,
    coeff_X_pow_mul',ite_eq_left hk]

theorem projectionFiber_coefficient_one_short {P : Finset (Finset ℕ)} {C : Finset ℕ} {k b q : ℕ}
    (hdown : DownwardFaces P) (hshift : ShiftedFaces P) (hext : FacesExtendTo P (k+b-1))
    (hC : C.card=k) (hBox : C ⊆ Finset.range (k+b)) (hq0 : 0 < q) (hq : q ≤ k+b)
    (hquota : q-prefixCount C q=b) (hb : 0 < b) (hlast : q-1 ∉ C) :
    ((projectionFiber P k b C).card : ℚ) = coeff k (shiftedFaceSeries P *
      momentSubst (X^(prefixCount C q)*(1-X)^b)) := by
  rw [projectionFiber_eq_pattern P hC hBox hq0 hq hquota hb hlast]
  have hS : (C ∩ Finset.range q).card ≤ k :=
    (Finset.card_le_card Finset.inter_subset_left).trans_eq hC
  have hSq : (C ∩ Finset.range q).card ≤ q :=
    (Finset.card_le_card Finset.inter_subset_right).trans_eq (Finset.card_range _)
  change q-(C ∩ Finset.range q).card=b at hquota
  rw [shiftedPattern_coefficient_missing_last hdown hshift hext Finset.inter_subset_right hS
    hq0 (fun h => hlast (Finset.mem_inter.mp h).1) (by omega),hquota]
  rfl

theorem projectionFiber_terminalWeight_one_short_aux {P : Finset (Finset ℕ)} {C : Finset ℕ} {k b q : ℕ}
    (hdown : DownwardFaces P) (hshift : ShiftedFaces P) (hext : FacesExtendTo P (k+b-1))
    (hC : C.card=k) (hBox : C ⊆ Finset.range (k+b)) (hq0 : 0 < q) (hq : q ≤ k+b)
    (hquota : q-prefixCount C q=b) (hb : 0 < b) (hlast : q-1 ∉ C) :
    ((projectionFiber P k b C).card : ℚ) =
      ∑ i ∈ Finset.range (k-prefixCount C q+1), coeff i (shiftedNormalized P (k+b)) := by
  let i := prefixCount C q
  let H := shiftedNormalized P (k+b)
  have hi : i ≤ k := (Finset.card_le_card Finset.inter_subset_left).trans_eq hC
  rw [projectionFiber_coefficient_one_short hdown hshift hext hC hBox hq0 hq hquota hb hlast]
  change coeff k (shiftedFaceSeries P*momentSubst (X^i*(1-X)^b)) =
    ∑ u ∈ Finset.range (k-i+1), coeff u H
  have HC := phi_eq_subst_coeff (Nat.le_add_right k b) ((X^i*(1-X)^b)*H)
  rw [map_mul momentSubst,mul_comm (momentSubst (X^i*(1-X)^b)),← mul_assoc,
    shiftedNormalized_substitution] at HC
  rw [← HC,show (X^i*(1-X)^b)*H = X^i*((1-X)^b*H) by ring]
  have HS := phi_X_pow_mul (k-i) (k-i+b) i ((1-X)^b*H)
  rw [Nat.sub_add_cancel hi,show k-i+b+i=k+b by omega] at HS
  rw [HS]
  have Hpass (c : ℕ) : phi (k-i) (k-i+c) ((1-X)^c*H) = phi (k-i) (k-i) H := by
    induction c with
    | zero => simp
    | succ c ih =>
      rw [pow_succ',mul_assoc,show k-i+(c+1)=(k-i+c)+1 by omega,
        phi_pascal (Nat.le_add_right _ _),ih]
  rw [Hpass]
  simp [phi]


theorem coeff_one_sub_X_telescope (H : ℚ⟦X⟧) (n : ℕ) :
    (∑ i ∈ Finset.range (n+1), coeff i ((1-X)*H)) = coeff n H := by
  induction n with
  | zero => simp [sub_mul]
  | succ n ih =>
    rw [Finset.sum_range_succ,ih,sub_mul,one_mul,map_sub,coeff_succ_X_mul]
    ring

/-- At one short of the usual facet depth, a projection fibre is
a single coefficient of the smaller normalized series. -/
theorem projectionFiber_terminalWeight_one_short {P : Finset (Finset ℕ)} {C : Finset ℕ} {k b q : ℕ}
    (hdown : DownwardFaces P) (hshift : ShiftedFaces P) (hext : FacesExtendTo P (k+b-1))
    (hC : C.card=k) (hBox : C⊆Finset.range (k+b)) (hq0 : 0<q) (hq : q≤k+b)
    (hquota : q-prefixCount C q=b) (hb : 0<b) (hlast : q-1∉C) :
    ((projectionFiber P k b C).card : ℚ) = coeff (k-prefixCount C q) (shiftedNormalized P (k+b-1)) := by
  rw [projectionFiber_terminalWeight_one_short_aux hdown hshift hext hC hBox hq0 hq hquota hb hlast]
  have H := shiftedNormalized_shift_depth P (k+b-1) 1
  rw [show k+b-1+1=k+b by omega,pow_one] at H
  rw [H,coeff_one_sub_X_telescope]

#print axioms projectionFiber_terminalWeight_one_short

end HTTrees
