module

public import HTTrees.ShiftedQuotaWeights
public import HTTrees.QuotaSuccessRatio
public import HTTrees.PivotalMiddleMoment
public import HTTrees.CrossPrefix

@[expose] public section

namespace HTTrees

open PowerSeries ForestAnalytic
open scoped PowerSeries

noncomputable def traceWeight (P : Finset (Finset ℕ)) (k b m : ℕ) (S : Finset ℕ) : ℚ :=
  (((shiftedRank P k).filter (fun A => cappedProjection A k b∩Finset.range m=S)).card : ℚ)

theorem traceWeight_nonneg (P : Finset (Finset ℕ)) (k b m : ℕ) (S : Finset ℕ) :
    0≤traceWeight P k b m S := by unfold traceWeight; positivity

theorem traceWeight_eq_zero_of_card {P : Finset (Finset ℕ)} {k b m : ℕ} {S : Finset ℕ}
    (h : k<S.card) : traceWeight P k b m S=0 := by
  unfold traceWeight
  have H : ((shiftedRank P k).filter (fun A => cappedProjection A k b∩Finset.range m=S))=∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro A hA
    obtain ⟨H1,H2⟩ := Finset.mem_filter.mp hA
    have Hk := (Finset.mem_filter.mp H1).2
    have HC := cappedProjection_card Hk b
    have HS : S.card ≤ (cappedProjection A k b).card := by
      rw [← H2]
      exact Finset.card_le_card Finset.inter_subset_left
    omega
  rw [H,Finset.card_empty,Nat.cast_zero]

theorem traceWeight_eq_zero_of_failures {P : Finset (Finset ℕ)} {k b m : ℕ} {S : Finset ℕ}
    (hm : m≤k+b) (h : b<m-S.card) : traceWeight P k b m S=0 := by
  unfold traceWeight
  have H : ((shiftedRank P k).filter (fun A => cappedProjection A k b∩Finset.range m=S))=∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro A hA
    have H2 := (Finset.mem_filter.mp hA).2
    have HC := prefixCount_cappedProjection (A:=A) hm
    change (cappedProjection A k b∩Finset.range m).card=max (prefixCount A m) (m-b) at HC
    rw [H2] at HC
    omega
  rw [H,Finset.card_empty,Nat.cast_zero]

private theorem prefixCount_eq_before_quota {A : Finset ℕ} {k b m : ℕ}
    (hm : m≤k+b) (hf : m-prefixCount (cappedProjection A k b) m<b) :
    ∀ q≤m, prefixCount (cappedProjection A k b) q=prefixCount A q := by
  intro q hq
  have H := (missingPrefix_mono (cappedProjection A k b) hq).trans_lt hf
  change q-prefixCount (cappedProjection A k b) q<b at H
  have hp := prefixCount_cappedProjection (A:=A) (hq.trans hm)
  change prefixCount (cappedProjection A k b) q=max (prefixCount A q) (q-b) at hp
  have Hq := prefixCount_le_prefix_length (cappedProjection A k b) q
  omega

theorem cappedTrace_eq_iff_before_quota {A S : Finset ℕ} {k b m : ℕ}
    (hm : m≤k+b) (hf : m-S.card<b) :
    cappedProjection A k b∩Finset.range m=S ↔ A∩Finset.range m=S := by
  let C := cappedProjection A k b
  have H (hc : m-prefixCount C m<b) : C∩Finset.range m=A∩Finset.range m := by
    have hc' := prefixCount_eq_before_quota hm hc
    ext x
    simp only [Finset.mem_inter,Finset.mem_range]
    by_cases h : x<m
    · have h1 := hc' x (by omega)
      have h2 := hc' (x+1) (by omega)
      change prefixCount C (x+1)=prefixCount A (x+1) at h2
      change prefixCount C x=prefixCount A x at h1
      rw [prefixCount_succ_exact,prefixCount_succ_exact,h1] at h2
      by_cases hA : x∈A <;> by_cases hC : x∈C <;> simp_all
    · simp [h]
  constructor
  · intro hs
    have hc : m-prefixCount C m<b := by change m-(C∩Finset.range m).card<b; rwa [hs]
    change C∩Finset.range m=S at hs
    rwa [H hc] at hs
  · intro hs
    have He : prefixCount A m=S.card := congrArg Finset.card hs
    have HC := prefixCount_cappedProjection (A:=A) hm
    change prefixCount C m=max (prefixCount A m) (m-b) at HC
    have hc : m-prefixCount C m<b := by rw [HC,He]; omega
    rwa [show cappedProjection A k b=C from rfl,H hc]

theorem traceWeight_before_quota {P : Finset (Finset ℕ)} {S : Finset ℕ} {k b m : ℕ}
    (hd : DownwardFaces P) (hs : ShiftedFaces P) (he : FacesExtendTo P (k+b))
    (hS : S⊆Finset.range m) (hk : S.card≤k) (hf : m-S.card<b) (hm : m≤k+b) :
    traceWeight P k b m S =
      quotaWeight (shiftedNormalized P (k+b)) (k-S.card) (b-(m-S.card)) := by
  unfold traceWeight
  have H : (shiftedRank P k).filter (fun A => cappedProjection A k b∩Finset.range m=S)
         = shiftedPattern P m k S := by
    unfold shiftedPattern
    ext A
    simp only [Finset.mem_filter,cappedTrace_eq_iff_before_quota hm hf]
  rw [H]
  exact shiftedPattern_count_quotaWeight hd hs he hS hk (by omega)

theorem traceWeight_forced_success {P : Finset (Finset ℕ)} {S : Finset ℕ} {k b m : ℕ}
    (hm : m<k+b) (hS : S⊆Finset.range m) (hf : m-S.card=b) :
    traceWeight P k b (m+1) (insert m S)=traceWeight P k b m S := by
  unfold traceWeight
  apply congrArg (fun U : Finset (Finset ℕ) => (U.card : ℚ))
  ext A
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hAr,H⟩
    refine ⟨hAr,?_⟩
    have E := congrArg (fun U : Finset ℕ => U∩Finset.range m) H
    rw [Finset.inter_assoc,Finset.inter_eq_right.mpr (Finset.range_subset_range.mpr (Nat.le_succ _))] at E
    have he : insert m S∩Finset.range m=S := by
      ext z
      simp only [Finset.mem_inter,Finset.mem_insert,Finset.mem_range]
      constructor
      · rintro ⟨rfl | hz,ht⟩
        · exact False.elim (Nat.lt_irrefl _ ht)
        · exact hz
      · exact fun hz => ⟨Or.inr hz,Finset.mem_range.mp (hS hz)⟩
    exact E.trans he
  · rintro ⟨hAr,H⟩
    let C := cappedProjection A k b
    have Hm : prefixCount C m=S.card := congrArg Finset.card H
    have hC := (Finset.mem_filter.mp hAr).2
    have HQ := quota_fills_tail (cappedProjection_card hC b) (cappedProjection_subset A k b)
      (Nat.le_of_lt hm) (by rw [Hm,hf])
    refine ⟨hAr,?_⟩
    change C∩Finset.range (m+1)=insert m S
    have hmem : m∈C := by
      change m∈cappedProjection A k b
      rw [HQ]
      exact Finset.mem_union.mpr (Or.inr (Finset.mem_sdiff.mpr
        ⟨Finset.mem_range.mpr hm,by simp⟩))
    rw [Finset.range_add_one,Finset.inter_insert_of_mem hmem,H]

/-- At every relevant layer the next-success mass obeys the uniform-limit
bound, including both exhausted-quota cases. -/
theorem traceWeight_success_limit {P : Finset (Finset ℕ)} {S : Finset ℕ} {k b m : ℕ}
    (hd : DownwardFaces P) (hs : ShiftedFaces P) (he : FacesExtendTo P (k+b))
    (hm : m<k+b) (hS : S⊆Finset.range m) (hi : S.card≤k) (hj : m-S.card≤b) :
    traceWeight P k b (m+1) (insert m S) ≤
      (((k-S.card : ℕ) : ℚ)/((k+b-m : ℕ) : ℚ))*traceWeight P k b m S := by
  have hSm : m∉S := fun h => (Nat.lt_irrefl _) (Finset.mem_range.mp (hS h))
  have hci : (insert m S).card=S.card+1 := Finset.card_insert_of_notMem hSm
  have hinc : insert m S⊆Finset.range (m+1) :=
    Finset.insert_subset_iff.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_self _),
      hS.trans (Finset.range_subset_range.mpr (Nat.le_succ _))⟩
  have hSC : S.card≤m := by simpa using Finset.card_le_card hS
  by_cases hk : S.card=k
  · rw [traceWeight_eq_zero_of_card (by omega : k<(insert m S).card),hk,Nat.sub_self,Nat.cast_zero,zero_div,zero_mul]
  by_cases hh : m-S.card=b
  · rw [traceWeight_forced_success hm hS hh,show k+b-m=k-S.card by omega,
      div_self (by exact_mod_cast (show k-S.card≠0 by omega)),one_mul]
  have hlt : m-S.card<b := by omega
  have hlt' : m+1-(insert m S).card<b := by rw [hci]; omega
  rw [traceWeight_before_quota hd hs he hS hi hlt (by omega),
    traceWeight_before_quota hd hs he hinc (by omega) hlt' (by omega),hci,
    show m+1-(S.card+1)=m-S.card by omega,show k-(S.card+1)=(k-S.card)-1 by omega]
  have HG := quota_nextSuccess_uniform_bound (shiftedNormalized_coeffNN hd hs he)
    (b:=b-(m-S.card)) (show 0<k-S.card by omega)
  rw [show k-S.card+(b-(m-S.card))=k+b-m by omega] at HG
  rw [div_mul_eq_mul_div]
  exact (le_div_iff₀ (by exact_mod_cast (show 0<k+b-m by omega))).mpr (by simpa only [mul_comm] using HG)

#print axioms traceWeight_success_limit

end HTTrees
