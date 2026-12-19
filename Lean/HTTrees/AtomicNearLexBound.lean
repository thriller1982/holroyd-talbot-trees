module

public import HTTrees.NearLexBound
public import HTTrees.QuotaAtomicMass

@[expose] public section

namespace HTTrees

open PowerSeries ForestAnalytic
open scoped PowerSeries

private theorem atomicNearLex_sum_bound {A : Finset (Finset ℕ)} {H : ℚ⟦X⟧} {k b : ℕ} (hH : CoeffNN H)
    (s : ℚ) (h : ∀ i, 0 < i → i ≤ k →
      ((nearLexSlice A k b i).card : ℚ) ≤ atomicQuotaMass (PowerSeries.X^i) k (b-1) s) :
    (∑ i ∈ Finset.range (k+1),coeff i H*((nearLexSlice A k b i).card : ℚ))  ≤ 
      coeff 0 H*((k+b-1).choose k : ℚ)+atomicQuotaMass H k (b-1) s := by
  rw [atomicQuotaMass_mixture]
  simp only [Finset.sum_range_succ']
  have H0 : ((nearLexSlice A k b 0).card : ℚ) ≤ ((k+b-1).choose k : ℚ) := by
    have HC := nearLexSlice_card_le A k b 0
    simp only [Nat.sub_zero] at HC
    exact_mod_cast HC
  have h0 := mul_le_mul_of_nonneg_left H0 (hH 0)
  have ht :
      (∑ i ∈ Finset.range k,coeff (i+1) H*((nearLexSlice A k b (i+1)).card : ℚ))  ≤ 
      ∑ i ∈ Finset.range k,coeff (i+1) H*atomicQuotaMass (PowerSeries.X^(i+1)) k (b-1) s := by
    exact Finset.sum_le_sum (fun i hi =>
      mul_le_mul_of_nonneg_left (h _ (by omega) (Nat.lt_iff_add_one_le.mp (Finset.mem_range.mp hi))) (hH _))
  have hpos : 0 ≤ coeff 0 H*atomicQuotaMass (PowerSeries.X^0) k (b-1) s :=
    mul_nonneg (hH 0) (atomicQuotaMass_bounds (coeffNN_X.pow 0) k (b-1) s).1
  linarith

/-- A common admissible cut bounds every positive-index slice on both sides. -/
theorem shifted_atomicNearLex_positive_slices {A B : Finset (Finset ℕ)} {k b : ℕ}
    (hk : 0 < k) (hb : 0 < b)
    (hsA : ShiftedFaces A) (hsB : ShiftedFaces B)
    (hCross : ∀ S∈A,∀ T∈B,¬Disjoint S T) :
    ∃ s : ℚ, QuotaAdmissibleCut (k-1) (b-1) s ∧
      (∀ i, 0 < i → i ≤ k →
        ((nearLexSlice A k b i).card : ℚ) ≤ atomicQuotaMass (PowerSeries.X^i) k (b-1) s) ∧
      (∀ j, 0 < j → j ≤ b →
        ((nearLexSlice B b k j).card : ℚ) ≤ atomicQuotaMass (PowerSeries.X^j) b (k-1) (1-s)) := by
  let m := k+b
  let N := 2^m
  let cut (t : ℕ) : ℚ := (t : ℚ)/2^m
  let Good (t : ℕ) := QuotaAdmissibleCut (k-1) (b-1) (cut t)
  let I := Finset.Icc 1 k
  let J := Finset.Icc 1 b
  let L (i t : ℕ) := ((nearLexSlice A k b i).card : ℚ) ≤ atomicQuotaMass (PowerSeries.X^i) k (b-1) (cut t)
  let R (j t : ℕ) := ((nearLexSlice B b k j).card : ℚ) ≤ atomicQuotaMass (PowerSeries.X^j) b (k-1) (1-cut t)
  have hc : Monotone cut := fun u v h => div_le_div_of_nonneg_right (by exact_mod_cast h) (by positivity)
  have hc1 : cut N=1 := by dsimp [cut,N]; push_cast; field_simp
  have Hmono (p q i : ℕ) (hi : i ≤ p) :
      quotaWeight (PowerSeries.X^i) p q=(((p+q-i).choose (p-i) : ℕ) : ℚ) := by
    have H := phi_X_pow_mul (p-i) (p-i+q) i 1
    rw [Nat.sub_add_cancel hi,show p-i+q+i=p+q by omega,mul_one,phi_one] at H
    simpa [quotaWeight,show p-i+q=p+q-i by omega] using H
  have Hleft (i : ℕ) (hi : i∈I) : L i N := by
    have hi' := (Finset.mem_Icc.mp hi).2
    dsimp only [L]
    rw [hc1,atomicQuotaMass_one,Hmono _ _ _ hi',show k+(b-1)-i=k+b-i-1 by omega]
    exact_mod_cast nearLexSlice_card_le A k b i
  have Hright (j : ℕ) (hj : j∈J) : R j 0 := by
    have hj' := (Finset.mem_Icc.mp hj).2
    dsimp only [R,cut]
    rw [Nat.cast_zero,zero_div,sub_zero,atomicQuotaMass_one,Hmono _ _ _ hj',
      show b+(k-1)-j=b+k-j-1 by omega]
    exact_mod_cast nearLexSlice_card_le B b k j
  have Hpair (i : ℕ) (hi : i∈I) (j : ℕ) (hj : j∈J) : ∃ t ≤ N,Good t ∧ L i t ∧ R j t := by
    have hi' := Finset.mem_Icc.mp hi
    have hj' := Finset.mem_Icc.mp hj
    let p := k-i
    let q := b-j
    have hX : nearLexSlice A k b i⊆(Finset.range (p+q+(j-1))).powerset := by
      intro S hS
      apply Finset.mem_powerset.mpr
      rw [show p+q+(j-1)=k+b-i-1 by dsimp [p,q]; omega]
      exact (mem_nearLexSlice.mp hS).1
    have hY : nearLexSlice B b k j⊆(Finset.range (p+q+(i-1))).powerset := by
      intro T hT
      apply Finset.mem_powerset.mpr
      rw [show p+q+(i-1)=b+k-j-1 by dsimp [p,q]; omega]
      exact (mem_nearLexSlice.mp hT).1
    have HX (S : Finset ℕ) (hS : S∈nearLexSlice A k b i) : S.card=p := (mem_nearLexSlice.mp hS).2.1
    have HY (T : Finset ℕ) (hT : T∈nearLexSlice B b k j) : T.card=q := (mem_nearLexSlice.mp hT).2.1
    have Hcross (S : Finset ℕ) (hS : S∈nearLexSlice A k b i)
        (T : Finset ℕ) (hT : T∈nearLexSlice B b k j) : ¬Disjoint S T :=
      one_le_inter_card_iff_notDisjoint.mp (nearLexSlice_cross hsB
        (fun S hS T hT => one_le_inter_card_iff_notDisjoint.mpr (hCross S hS T hT)) hi'.2 hj'.2 hS hT)
    obtain ⟨s,hs,h1,h2⟩ := nearLex_pair_cut (a:=i) (d:=j) hX hY
      (nearLexSlice_shifted hsA k b i) (nearLexSlice_shifted hsB b k j) HX HY Hcross
    rw [← atomicQuotaMass_eq_at_admissible (hs.lift i (j-1))] at h1
    rw [← atomicQuotaMass_eq_at_admissible (hs.compl.lift j (i-1))] at h2
    obtain ⟨t,ht,he⟩ := hs.dyadic
    let t' := t*2^(m-(p+q))
    have hm : p+q ≤ m := by dsimp [m,p,q]; omega
    have htr : t' ≤ N := by
      dsimp [t',N]
      refine (Nat.mul_le_mul_right _ ht).trans_eq ?_
      rw [← pow_add,Nat.add_sub_cancel' hm]
    have hEq : s=cut t' := he.trans (quotaDyadic_refine hm)
    rw [hEq,show p+i=k by dsimp [p]; omega,show q+(j-1)=b-1 by dsimp [q]; omega] at h1
    rw [hEq,show q+j=b by dsimp [q]; omega,show p+(i-1)=k-1 by dsimp [p]; omega] at h2
    have Hgood : Good t' := by
      change QuotaAdmissibleCut (k-1) (b-1) (cut t')
      rw [← hEq]
      have K := hs.lift (i-1) (j-1)
      rwa [show p+(i-1)=k-1 by dsimp [p]; omega,show q+(j-1)=b-1 by dsimp [q]; omega] at K
    exact ⟨t',htr,Hgood,h1,h2⟩
  obtain ⟨t,ht,hGood,HL,HR⟩ := exists_monotone_joint_cut_on I J N L R Good
    (by change QuotaAdmissibleCut (k-1) (b-1) (cut 0); simp only [cut,Nat.cast_zero,zero_div]; exact .zero _ _)
    (by change QuotaAdmissibleCut (k-1) (b-1) (cut N); rw [hc1]; exact .one _ _)
    (fun i hi x y hxy _ hl => hl.trans (atomicQuotaMass_mono (coeffNN_X.pow i) _ _ (hc hxy)))
    Hleft
    (fun j hj x y hxy _ hr => hr.trans (atomicQuotaMass_mono (coeffNN_X.pow j) _ _ (sub_le_sub_left (hc hxy) _)))
    Hright Hpair
  exact ⟨cut t,hGood,
    fun i hi hk => HL i (Finset.mem_Icc.mpr ⟨hi,hk⟩),
    fun j hj hb => HR j (Finset.mem_Icc.mpr ⟨hj,hb⟩)⟩

/-- Near-cross bound at exactly one fewer available position, in count form.
The extra terms retain the ambient constant coefficients. -/
theorem shifted_atomicNearLex_count_admissible {P Q A B : Finset (Finset ℕ)} {k b : ℕ}
    (hk : 0 < k) (hb : 0 < b)
    (hdP : DownwardFaces P) (hsP : ShiftedFaces P) (heP : FacesExtendTo P (k+b-1))
    (hdQ : DownwardFaces Q) (hsQ : ShiftedFaces Q) (heQ : FacesExtendTo Q (k+b-1))
    (hA : A⊆P) (hB : B⊆Q) (hsA : ShiftedFaces A) (hsB : ShiftedFaces B)
    (hrA : ∀ S∈A,S.card=k) (hrB : ∀ T∈B,T.card=b)
    (hCross : ∀ S∈A,∀ T∈B,¬Disjoint S T) :
    let H := shiftedNormalized P (k+b-1)
    let G := shiftedNormalized Q (k+b-1)
    ∃ s : ℚ, QuotaAdmissibleCut (k-1) (b-1) s ∧
      (A.card : ℚ) ≤ atomicQuotaMass H k (b-1) s+coeff 0 H*((k+b-1).choose k : ℚ) ∧
      (B.card : ℚ) ≤ atomicQuotaMass G b (k-1) (1-s)+coeff 0 G*((k+b-1).choose b : ℚ) := by
  obtain ⟨s,hGood,HL,HR⟩ := shifted_atomicNearLex_positive_slices hk hb hsA hsB hCross
  let H := shiftedNormalized P (k+b-1)
  let G := shiftedNormalized Q (k+b-1)
  refine ⟨s,hGood,?_,?_⟩
  · rw [add_comm]
    exact (nearLex_card_bound hdP hsP heP hA hsA hrA hb).trans
      (atomicNearLex_sum_bound (shiftedNormalized_coeffNN hdP hsP heP) _ HL)
  · rw [add_comm]
    have hcomm : b+k-1=k+b-1 := by omega
    simpa only [hcomm] using (nearLex_card_bound hdQ hsQ (by rwa [hcomm]) hB hsB hrB hk).trans
      (atomicNearLex_sum_bound (shiftedNormalized_coeffNN hdQ hsQ (by rwa [hcomm])) _
        HR)


theorem shifted_atomicNearLex_count {P Q A B : Finset (Finset ℕ)} {k b : ℕ}
    (hk : 0 < k) (hb : 0 < b)
    (hdP : DownwardFaces P) (hsP : ShiftedFaces P) (heP : FacesExtendTo P (k+b-1))
    (hdQ : DownwardFaces Q) (hsQ : ShiftedFaces Q) (heQ : FacesExtendTo Q (k+b-1))
    (hA : A⊆P) (hB : B⊆Q) (hsA : ShiftedFaces A) (hsB : ShiftedFaces B)
    (hrA : ∀ S∈A,S.card=k) (hrB : ∀ T∈B,T.card=b)
    (hCross : ∀ S∈A,∀ T∈B,¬Disjoint S T) :
    let H := shiftedNormalized P (k+b-1)
    let G := shiftedNormalized Q (k+b-1)
    ∃ s : ℚ, 0 ≤ s ∧ s ≤ 1 ∧
      (A.card : ℚ) ≤ atomicQuotaMass H k (b-1) s+coeff 0 H*((k+b-1).choose k : ℚ) ∧
      (B.card : ℚ) ≤ atomicQuotaMass G b (k-1) (1-s)+coeff 0 G*((k+b-1).choose b : ℚ) := by
  obtain ⟨s,hs,h1,h2⟩ := shifted_atomicNearLex_count_admissible hk hb hdP hsP heP hdQ hsQ heQ
    hA hB hsA hsB hrA hrB hCross
  exact ⟨s,hs.bounds.1,hs.bounds.2,h1,h2⟩

#print axioms shifted_atomicNearLex_count

end HTTrees
