module

public import HTTrees.QuotaCutCard
public import HTTrees.QuotaProjectionMass
public import HTTrees.ShiftTermination
public import HTTrees.ShiftedQuotaWeights

@[expose] public section

namespace HTTrees

open PowerSeries ForestAnalytic
open scoped PowerSeries

theorem projected_bound_at_cut {P X : Finset (Finset ℕ)} {n k b t : ℕ}
    (hm : n=k+b) (hk : k≤n) (hb : 0<b) (ht : t≤2^n)
    (hd : DownwardFaces P) (hs : ShiftedFaces P) (he : FacesExtendTo P (k+b))
    (hX : X⊆P) (hsX : ShiftedFaces X) (hrX : ∀ A∈X,A.card=k)
    (hcard : (projectedFamily X k b).card≤(cutLayer n k t).card) :
    (X.card : ℚ) ≤ quotaPrefixMass (shiftedNormalized P n) k b ((t : ℚ)/2^n) := by
  subst n
  let H := shiftedNormalized P (k+b)
  rw [quotaPrefixMass_eq_cutLayer rfl hb ht H]
  exact (card_le_projected_terminalMass hd hs he hX hrX hb).trans
    (lexInitial_terminalMass_ge hk (projectedFamily_rank hrX) (projectedFamily_shifted hsX hrX)
      (cutLayer_lexInitial _ _ _) hcard _ (fun i _ => shiftedNormalized_coeffNN hd hs he i))

private theorem card_le_quotaWeight {P X : Finset (Finset ℕ)} {k b : ℕ}
    (hX : X⊆P) (hrX : ∀ A∈X,A.card=k) :
    (X.card : ℚ) ≤ quotaWeight (shiftedNormalized P (k+b)) k b := by
  rw [quotaWeight_shiftedNormalized]
  exact_mod_cast Finset.card_le_card (fun A hA => Finset.mem_filter.mpr ⟨hX hA,hrX A hA⟩ :
    X⊆shiftedRank P k)

private theorem cross_empty_of_zero_rank_left {X Y : Finset (Finset ℕ)}
    (hrX : ∀ A∈X,A.card=0) (hCross : ∀ A∈X,∀ B∈Y,¬Disjoint A B) (h : X.Nonempty) :
    Y=∅ := by
  obtain ⟨A,hA⟩ := h
  have H := Finset.card_eq_zero.mp (hrX A hA)
  exact Finset.eq_empty_iff_forall_notMem.mpr (fun B hB => hCross A hA B hB (by simp [H]))

/-- Cross-lex bound for two shifted ambient complexes with a common
quota depth. The probabilities are expressed first as exact count masses. -/
theorem shifted_crossLex_count {P Q X Y : Finset (Finset ℕ)} {k b : ℕ}
    (hdP : DownwardFaces P) (hsP : ShiftedFaces P) (heP : FacesExtendTo P (k+b))
    (hdQ : DownwardFaces Q) (hsQ : ShiftedFaces Q) (heQ : FacesExtendTo Q (k+b))
    (hX : X⊆P) (hY : Y⊆Q) (hsX : ShiftedFaces X) (hsY : ShiftedFaces Y)
    (hrX : ∀ A∈X,A.card=k) (hrY : ∀ B∈Y,B.card=b)
    (hCross : ∀ A∈X,∀ B∈Y,¬Disjoint A B) :
    ∃ s : ℚ, 0≤s ∧ s≤1 ∧
      (X.card : ℚ) ≤ quotaPrefixMass (shiftedNormalized P (k+b)) k b s ∧
      (Y.card : ℚ) ≤ quotaPrefixMass (shiftedNormalized Q (k+b)) b k (1-s) := by
  by_cases hk : k=0
  · subst k
    by_cases h : X.Nonempty
    · have hY₀ := cross_empty_of_zero_rank_left hrX hCross h
      refine ⟨1,by norm_num,le_rfl,?_,?_⟩
      · rw [quotaPrefixMass_at_one]
        exact card_le_quotaWeight hX hrX
      · simp [hY₀,quotaPrefixMass_at_zero]
    · have hX₀ := Finset.not_nonempty_iff_eq_empty.mp h
      refine ⟨0,le_rfl,by norm_num,?_,?_⟩
      · simp [hX₀,quotaPrefixMass_at_zero]
      · rw [sub_zero,quotaPrefixMass_at_one]
        simpa only [Nat.zero_add,Nat.add_zero] using (card_le_quotaWeight (k:=b) (b:=0) hY hrY)
  by_cases hb : b=0
  · subst b
    by_cases h : Y.Nonempty
    · have hX₀ := cross_empty_of_zero_rank_left hrY (fun B hB A hA hdis => hCross A hA B hB hdis.symm) h
      refine ⟨0,le_rfl,by norm_num,?_,?_⟩
      · simp [hX₀,quotaPrefixMass_at_zero]
      · rw [sub_zero,quotaPrefixMass_at_one]
        simpa only [Nat.zero_add,Nat.add_zero] using (card_le_quotaWeight (k:=0) (b:=k) hY hrY)
    · have hY₀ := Finset.not_nonempty_iff_eq_empty.mp h
      refine ⟨1,by norm_num,le_rfl,?_,?_⟩
      · rw [quotaPrefixMass_at_one]
        exact card_le_quotaWeight hX hrX
      · simp [hY₀,quotaPrefixMass_at_zero]
  let n := k+b
  let u := (projectedFamily X k b).card
  have hc := projectedFamily_card_cross hsX hsY hrX hrY hCross
  have hu : u≤n.choose k := by dsimp [u,n]; omega
  obtain ⟨t,ht,htc⟩ := exists_cutLayer_card (n:=n) (k:=k) (u:=u) (by dsimp [n]; omega) hu
  let t' := 2^n-t
  have ht' : t'≤2^n := Nat.sub_le ..
  have Hc := cutLayer_complement_card (n:=n) (k:=k) (by dsimp [n]; omega) ht
  change _+(cutLayer n (n-k) t').card=_ at Hc
  rw [htc,show n-k=b by dsimp [n]; omega] at Hc
  have Hc' : (projectedFamily Y b k).card≤(cutLayer n b t').card := by dsimp [u,n] at *; omega
  let s : ℚ := (t : ℚ)/2^n
  have hsc : 1-s=(t' : ℚ)/2^n := by
    dsimp [s,t']
    rw [Nat.cast_sub ht,Nat.cast_pow,Nat.cast_ofNat]
    field_simp
  refine ⟨s,by dsimp [s]; positivity,?_,?_,?_⟩
  · apply (div_le_iff₀ (by positivity : 0<(2 : ℚ)^n)).mpr
    rw [one_mul]
    exact_mod_cast ht
  · exact projected_bound_at_cut rfl (by omega) (by omega) ht hdP hsP heP hX hsX hrX htc.ge
  · rw [hsc]
    have hm : n=b+k := by dsimp [n]; omega
    exact projected_bound_at_cut hm (by omega) (by omega) ht' hdQ hsQ
      (by rwa [← hm]) hY hsY hrY Hc'

/-- The probability form of the cross-lex bound, with no external
numerical tests or probabilistic axioms. -/
theorem shifted_crossLex {P Q X Y : Finset (Finset ℕ)} {k b : ℕ}
    (hdP : DownwardFaces P) (hsP : ShiftedFaces P) (heP : FacesExtendTo P (k+b))
    (hdQ : DownwardFaces Q) (hsQ : ShiftedFaces Q) (heQ : FacesExtendTo Q (k+b))
    (hX : X⊆P) (hY : Y⊆Q) (hsX : ShiftedFaces X) (hsY : ShiftedFaces Y)
    (hrX : ∀ A∈X,A.card=k) (hrY : ∀ B∈Y,B.card=b)
    (hCross : ∀ A∈X,∀ B∈Y,¬Disjoint A B)
    (hp : 0<quotaWeight (shiftedNormalized P (k+b)) k b)
    (hq : 0<quotaWeight (shiftedNormalized Q (k+b)) b k) :
    ∃ s : ℚ, 0≤s ∧ s≤1 ∧
      (X.card : ℚ)/quotaWeight (shiftedNormalized P (k+b)) k b ≤
        quotaPrefixCDF (shiftedNormalized P (k+b)) k b s ∧
      (Y.card : ℚ)/quotaWeight (shiftedNormalized Q (k+b)) b k ≤
        quotaPrefixCDF (shiftedNormalized Q (k+b)) b k (1-s) := by
  obtain ⟨s,h0,h1,Hp,Hq⟩ := shifted_crossLex_count hdP hsP heP hdQ hsQ heQ hX hY hsX hsY hrX hrY hCross
  refine ⟨s,h0,h1,div_le_div_of_nonneg_right Hp hp.le,div_le_div_of_nonneg_right Hq hq.le⟩

#print axioms shifted_crossLex

end HTTrees
