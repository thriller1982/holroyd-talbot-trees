module

public import HTTrees.ExteriorBranchMeasureSeries
public import HTTrees.CoeffRank

@[expose] public section

namespace HTTrees.Exterior

open ExactCover PowerSeries
open scoped BigOperators PowerSeries

variable {V L : Type*} [Field L] [CharZero L] [LinearOrder V] [Fintype V]

/-- The extra contribution to the ambient sum is the shifted sum of
actual branch boundary series, with no approximation or homology error. -/
theorem independent_support_ambientSum_branch_identity {G : SimpleGraph V} {H J C : Finset V}
    (l : List V) (hl : l.Nodup) (hH : ∀ u∈l,u∈H) (hL : ∀ u∈l,u∉C)
    (hJ : H \ l.toFinset=J) (hC : C⊆J) (hCI : Independent G C)
    (a : V → L) (ha : ∀ x∉C,a x=0) (hn : ∀ x∈C,a x≠0) :
    ambientSumSeries G H J a =
      cycleSeries G J a + X*((branchDeletingDomains G H l).map (fun E => imageSeries G E a)).sum := by
  have HZ := independent_support_imageSeries_branch_split G H C l hl hH hL hCI a ha hn
  rw [hJ] at HZ
  have hJH : J⊆H := hJ ▸ Finset.sdiff_subset
  rw [ambientSumSeries_eq_image_add_link_homology hJH a (fun x hx => ha x (fun Hx => hx (hC Hx))),HZ,
    cycleSeries_eq_image_add_homology]
  ring

theorem independent_support_deletion_cycle_branch_identity {G : SimpleGraph V} {H J C : Finset V}
    (l : List V) (hl : l.Nodup) (hH : ∀ u∈l,u∈H) (hL : ∀ u∈l,u∉C)
    (hJ : H \ l.toFinset=J) (hCI : Independent G C)
    (a : V → L) (ha : ∀ x∉C,a x=0) (hn : ∀ x∈C,a x≠0) :
    cycleSeries G H a =
      cycleSeries G J a + X*((branchDeletingDomains G H l).map (fun E => imageSeries G E a)).sum +
        (homologySeries G H a-homologySeries G J a) := by
  have HZ := independent_support_imageSeries_branch_split G H C l hl hH hL hCI a ha hn
  rw [hJ] at HZ
  rw [cycleSeries_eq_image_add_homology G H a,cycleSeries_eq_image_add_homology G J a,HZ]
  ring

private theorem list_sum_mul_left' {R : Type*} [Semiring R] (a : R) (S : List R) :
    a*S.sum=(S.map (fun x => a*x)).sum := by
  induction S with
  | nil => simp
  | cons x S ih => simp only [List.sum_cons,mul_add,ih,List.map_cons]

theorem imageSeries_branch_defect {G : SimpleGraph V} {H J : Finset V}
    (l : List V) (hl : l.Nodup) (hH : ∀ u∈l,u∈H) (hJ : H \ l.toFinset=J) (a : V → L) :
    (1+X)*(imageSeries G H a-imageSeries G J a-X*((branchDeletingDomains G H l).map
      (fun E => imageSeries G E a)).sum) =
    -homologySeries G H a+homologySeries G J a+
      X*((branchDeletingDomains G H l).map (fun E => homologySeries G E a)).sum := by
  have HZ := independenceSeries_branch_split G H l hl hH
  rw [hJ] at HZ
  have E (B : List (Finset V)) :
      (1+X)*(B.map (fun E => imageSeries G E a)).sum =
        (B.map (fun E => independenceSeries G E X)).sum -
        (B.map (fun E => homologySeries G E a)).sum := by
    induction B with
    | nil => simp
    | cons D l ih =>
      simp only [List.map_cons,List.sum_cons,mul_add,(exterior_dimension_defect G D a).1,ih]
      ring
  rw [mul_sub,mul_sub,mul_left_comm _ X,E (branchDeletingDomains G H l),(exterior_dimension_defect G H a).1,
    (exterior_dimension_defect G J a).1,HZ]
  ring

private theorem coeff_zero_before_of_one_add_mul {P : ℤ⟦X⟧} {m : ℕ}
    (h : ∀ i≤m, coeff i ((1+X)*P)=0) : ∀ i≤m, coeff i P=0 := by
  intro i hi
  induction i with
  | zero =>
    have H := h 0 hi
    rwa [add_mul,one_mul,map_add,coeff_zero_X_mul,add_zero] at H
  | succ i ih =>
    have H := h (i+1) hi
    rw [add_mul,one_mul,map_add,coeff_succ_X_mul,ih (by omega),add_zero] at H
    exact H

theorem imageSeries_branch_prefix_of_vanishing {G : SimpleGraph V} {H J : Finset V}
    (l : List V) (hl : l.Nodup) (hH : ∀ u∈l,u∈H) (hJ : H \ l.toFinset=J) (a : V → L)
    {r : ℕ} (hH0 : ∀ i≤r, coeff i (homologySeries G H a)=0)
    (hJ0 : ∀ i≤r, coeff i (homologySeries G J a)=0)
    (hB0 : ∀ F∈branchDeletingDomains G H l, ∀ i<r, coeff i (homologySeries G F a)=0) :
    ∀ i≤r, coeff i (imageSeries G H a) =
      coeff i (imageSeries G J a + X*((branchDeletingDomains G H l).map
        (fun E => imageSeries G E a)).sum) := by
  have Eaux (B : List (Finset V)) (i : ℕ) (H : ∀ F∈B, coeff i (homologySeries G F a)=0) :
      coeff i ((B.map (fun F => homologySeries G F a)).sum)=0 := by
    induction B with
    | nil => simp
    | cons F B ih =>
      rw [List.map_cons,List.sum_cons,map_add,H F List.mem_cons_self,zero_add]
      exact ih (fun t ht => H t (List.mem_cons_of_mem _ ht))
  have E (i : ℕ) (hi : i<r) :
      coeff i (((branchDeletingDomains G H l).map (fun F => homologySeries G F a)).sum)=0 :=
    Eaux _ i (fun F hF => hB0 F hF i hi)
  have HE := coeff_zero_before_of_one_add_mul (m:=r) (P:=imageSeries G H a-imageSeries G J a-
    X*((branchDeletingDomains G H l).map (fun F => imageSeries G F a)).sum)
    (fun i hi => by
      rw [imageSeries_branch_defect l hl hH hJ a,map_add,map_add,map_neg,hH0 i hi,hJ0 i hi,neg_zero,zero_add,zero_add]
      cases i with
      | zero => rw [coeff_zero_X_mul]
      | succ i => rw [coeff_succ_X_mul,E i (by omega)])
  intro i hi
  have T := HE i hi
  simp only [map_sub] at T
  rw [map_add]
  omega

#print axioms independent_support_ambientSum_branch_identity
#print axioms imageSeries_branch_prefix_of_vanishing

end HTTrees.Exterior
