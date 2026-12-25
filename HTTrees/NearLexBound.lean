module

public import HTTrees.NearLexAccounting
public import HTTrees.NearLexPairCut
public import HTTrees.MonotoneJointCut
public import HTTrees.QuotaMixture
public import HTTrees.CrossLexUnshifted

@[expose] public section

namespace HTTrees

open PowerSeries ForestAnalytic
open scoped PowerSeries

private theorem nearLex_sum_bound {A : Finset (Finset ℕ)} {H : ℚ⟦X⟧} {k b : ℕ} (hH : CoeffNN H)
    (s : ℚ) (h : ∀ i, 0 < i → i ≤ k →
      ((nearLexSlice A k b i).card : ℚ) ≤ quotaPrefixMass (PowerSeries.X^i) k (b-1) s) :
    (∑ i ∈ Finset.range (k+1),coeff i H*((nearLexSlice A k b i).card : ℚ))  ≤ 
      coeff 0 H*((k+b-1).choose k : ℚ)+quotaPrefixMass H k (b-1) s := by
  rw [quotaPrefixMass_mixture]
  simp only [Finset.sum_range_succ']
  have H0 : ((nearLexSlice A k b 0).card : ℚ) ≤ ((k+b-1).choose k : ℚ) := by
    have HC := nearLexSlice_card_le A k b 0
    simp only [Nat.sub_zero] at HC
    exact_mod_cast HC
  have h0 := mul_le_mul_of_nonneg_left H0 (hH 0)
  have ht :
      (∑ i ∈ Finset.range k,coeff (i+1) H*((nearLexSlice A k b (i+1)).card : ℚ))  ≤ 
      ∑ i ∈ Finset.range k,coeff (i+1) H*quotaPrefixMass (PowerSeries.X^(i+1)) k (b-1) s := by
    exact Finset.sum_le_sum (fun i hi =>
      mul_le_mul_of_nonneg_left (h _ (by omega) (Nat.lt_iff_add_one_le.mp (Finset.mem_range.mp hi))) (hH _))
  have hpos : 0 ≤ coeff 0 H*quotaPrefixMass (PowerSeries.X^0) k (b-1) s :=
    mul_nonneg (hH 0) (quotaPrefixMass_bounds (coeffNN_X.pow 0) k (b-1) s).1
  linarith

/-- Near-cross bound at exactly one fewer available position, in count form.
The extra terms retain the ambient constant coefficients. -/
theorem shifted_nearLex_count {P Q A B : Finset (Finset ℕ)} {k b : ℕ}
    (hk : 0 < k) (hb : 0 < b)
    (hdP : DownwardFaces P) (hsP : ShiftedFaces P) (heP : FacesExtendTo P (k+b-1))
    (hdQ : DownwardFaces Q) (hsQ : ShiftedFaces Q) (heQ : FacesExtendTo Q (k+b-1))
    (hA : A⊆P) (hB : B⊆Q) (hsA : ShiftedFaces A) (hsB : ShiftedFaces B)
    (hrA : ∀ S∈A,S.card=k) (hrB : ∀ T∈B,T.card=b)
    (hCross : ∀ S∈A,∀ T∈B,¬Disjoint S T) :
    let H := shiftedNormalized P (k+b-1)
    let G := shiftedNormalized Q (k+b-1)
    ∃ s : ℚ, 0 ≤ s ∧ s ≤ 1 ∧
      (A.card : ℚ) ≤ quotaPrefixMass H k (b-1) s+coeff 0 H*((k+b-1).choose k : ℚ) ∧
      (B.card : ℚ) ≤ quotaPrefixMass G b (k-1) (1-s)+coeff 0 G*((k+b-1).choose b : ℚ) := by
  let m := k+b
  let N := 2^m
  let cut (t : ℕ) : ℚ := (t : ℚ)/2^m
  let I := Finset.Icc 1 k
  let J := Finset.Icc 1 b
  let L (i t : ℕ) := ((nearLexSlice A k b i).card : ℚ) ≤ quotaPrefixMass (PowerSeries.X^i) k (b-1) (cut t)
  let R (j t : ℕ) := ((nearLexSlice B b k j).card : ℚ) ≤ quotaPrefixMass (PowerSeries.X^j) b (k-1) (1-cut t)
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
    rw [hc1,quotaPrefixMass_at_one,Hmono _ _ _ hi',show k+(b-1)-i=k+b-i-1 by omega]
    exact_mod_cast nearLexSlice_card_le A k b i
  have Hright (j : ℕ) (hj : j∈J) : R j 0 := by
    have hj' := (Finset.mem_Icc.mp hj).2
    dsimp only [R,cut]
    rw [Nat.cast_zero,zero_div,sub_zero,quotaPrefixMass_at_one,Hmono _ _ _ hj',
      show b+(k-1)-j=b+k-j-1 by omega]
    exact_mod_cast nearLexSlice_card_le B b k j
  have Hpair (i : ℕ) (hi : i∈I) (j : ℕ) (hj : j∈J) : ∃ t ≤ N,L i t ∧ R j t := by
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
    exact ⟨t',htr,h1,h2⟩
  obtain ⟨t,ht,HL,HR⟩ := exists_monotone_joint_cut I J N L R
    (fun i hi x y hxy _ hl => hl.trans (quotaPrefixMass_mono (coeffNN_X.pow i) _ _ (hc hxy)))
    Hleft
    (fun j hj x y hxy _ hr => hr.trans (quotaPrefixMass_mono (coeffNN_X.pow j) _ _ (sub_le_sub_left (hc hxy) _)))
    Hright Hpair
  let H := shiftedNormalized P (k+b-1)
  let G := shiftedNormalized Q (k+b-1)
  have hcut : cut t ≤ 1 := (hc ht).trans_eq hc1
  refine ⟨cut t,by dsimp [cut]; positivity,hcut,?_,?_⟩
  · rw [add_comm]
    exact (nearLex_card_bound hdP hsP heP hA hsA hrA hb).trans
      (nearLex_sum_bound (shiftedNormalized_coeffNN hdP hsP heP) _ (fun i h0 hk => HL i (Finset.mem_Icc.mpr ⟨h0,hk⟩)))
  · rw [add_comm]
    have hcomm : b+k-1=k+b-1 := by omega
    simpa only [hcomm] using (nearLex_card_bound hdQ hsQ (by rwa [hcomm]) hB hsB hrB hk).trans
      (nearLex_sum_bound (shiftedNormalized_coeffNN hdQ hsQ (by rwa [hcomm])) _
        (fun j h0 hk => HR j (Finset.mem_Icc.mpr ⟨h0,hk⟩)))

theorem shiftedNormalized_coeff_zero {P : Finset (Finset ℕ)} (m : ℕ) (h0 : (∅ : Finset ℕ)∈P) :
    coeff 0 (shiftedNormalized P m)=1 := by
  rw [coeff_zero_eq_constantCoeff,shiftedNormalized,map_mul,map_pow,map_sub,map_one,constantCoeff_X,sub_zero,one_pow,one_mul,map_sum]
  simp only [map_pow,ratio,map_mul,constantCoeff_X,zero_mul]
  rw [Finset.sum_eq_single (∅ : Finset ℕ)]
  · simp
  · intro A hA hn
    exact zero_pow (Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr hn))
  · exact fun h => False.elim (h h0)

/-- Near-lex count bound for arbitrary (not necessarily shifted) cross-
intersecting subfamilies of shifted ambient complexes. -/
theorem nearLex_count {P Q A B : Finset (Finset ℕ)} {k b : ℕ}
    (hk : 0 < k) (hb : 0 < b)
    (hdP : DownwardFaces P) (hsP : ShiftedFaces P) (heP : FacesExtendTo P (k+b-1))
    (hdQ : DownwardFaces Q) (hsQ : ShiftedFaces Q) (heQ : FacesExtendTo Q (k+b-1))
    (hP₀ : (∅ : Finset ℕ)∈P) (hQ₀ : (∅ : Finset ℕ)∈Q)
    (hA : A⊆P) (hB : B⊆Q)
    (hrA : ∀ S∈A,S.card=k) (hrB : ∀ T∈B,T.card=b)
    (hCross : ∀ S∈A,∀ T∈B,¬Disjoint S T) :
    ∃ s : ℚ, 0 ≤ s ∧ s ≤ 1 ∧
      (A.card : ℚ) ≤ quotaPrefixMass (shiftedNormalized P (k+b-1)) k (b-1) s+((k+b-1).choose k : ℚ) ∧
      (B.card : ℚ) ≤ quotaPrefixMass (shiftedNormalized Q (k+b-1)) b (k-1) (1-s)+((k+b-1).choose b : ℚ) := by
  obtain ⟨U,V,hU,hV,hUc,hVc,hsU,hsV,hrU,hrV,hUV⟩ := exists_shifted_cross_pair
    hsP hsQ hA hB hrA hrB (fun S hS T hT => one_le_inter_card_iff_notDisjoint.mpr (hCross S hS T hT))
  obtain ⟨s,h0,h1,HU,HV⟩ := shifted_nearLex_count hk hb hdP hsP heP hdQ hsQ heQ hU hV hsU hsV hrU hrV
    (fun S hS T hT => one_le_inter_card_iff_notDisjoint.mp (hUV S hS T hT))
  rw [hUc,shiftedNormalized_coeff_zero _ hP₀,one_mul] at HU
  rw [hVc,shiftedNormalized_coeff_zero _ hQ₀,one_mul] at HV
  exact ⟨s,h0,h1,HU,HV⟩

theorem quotaWeight_mul_cdf {H : ℚ⟦X⟧} (hH : CoeffNN H) (k b : ℕ) (s : ℚ) :
    quotaWeight H k b*quotaPrefixCDF H k b s=quotaPrefixMass H k b s := by
  by_cases hz : quotaWeight H k b=0
  · have H := quotaPrefixMass_bounds hH k b s
    rw [hz,zero_mul]
    linarith
  · unfold quotaPrefixCDF
    field_simp

/-- The probability form of the manuscript's one-short cross bound
with the two binomial errors. -/
theorem nearLex {P Q A B : Finset (Finset ℕ)} {k b : ℕ}
    (hk : 0 < k) (hb : 0 < b)
    (hdP : DownwardFaces P) (hsP : ShiftedFaces P) (heP : FacesExtendTo P (k+b-1))
    (hdQ : DownwardFaces Q) (hsQ : ShiftedFaces Q) (heQ : FacesExtendTo Q (k+b-1))
    (hP₀ : (∅ : Finset ℕ)∈P) (hQ₀ : (∅ : Finset ℕ)∈Q)
    (hA : A⊆P) (hB : B⊆Q)
    (hrA : ∀ S∈A,S.card=k) (hrB : ∀ T∈B,T.card=b)
    (hCross : ∀ S∈A,∀ T∈B,¬Disjoint S T) :
    let H := shiftedNormalized P (k+b-1)
    let G := shiftedNormalized Q (k+b-1)
    ∃ s : ℚ, 0 ≤ s ∧ s ≤ 1 ∧
      (A.card : ℚ) ≤ quotaWeight H k (b-1)*quotaPrefixCDF H k (b-1) s+((k+b-1).choose k : ℚ) ∧
      (B.card : ℚ) ≤ quotaWeight G b (k-1)*quotaPrefixCDF G b (k-1) (1-s)+((k+b-1).choose b : ℚ) := by
  obtain ⟨s,h0,h1,HL,HR⟩ := nearLex_count hk hb hdP hsP heP hdQ hsQ heQ hP₀ hQ₀ hA hB hrA hrB hCross
  dsimp only
  exact ⟨s,h0,h1,by rwa [quotaWeight_mul_cdf (shiftedNormalized_coeffNN hdP hsP heP)],
    by rwa [quotaWeight_mul_cdf (shiftedNormalized_coeffNN hdQ hsQ heQ)]⟩

#print axioms nearLex_count
#print axioms nearLex

end HTTrees

