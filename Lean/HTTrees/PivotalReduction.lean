module

public import HTTrees.PivotalSectionsMass
public import HTTrees.PivotalRankReduction

@[expose] public section

namespace HTTrees

open PowerSeries ForestAnalytic
open scoped PowerSeries

theorem pivotalTrace_success_central_of_coeff
    {P : Finset (Finset ℕ)} {r v : ℕ} (hv : v+1≤2*r-2)
    (hd : DownwardFaces P) (hs : ShiftedFaces P) (he : FacesExtendTo P (r+(r-1)))
    {G : ℚ⟦X⟧} (hG : CoeffNN G)
    (hcoeff : ∀ j ≤ r, coeff j (shiftedNormalized P (r+(r-1)))=coeff j G)
    (hsmooth : ∀ j ≤ r, SmoothNN (differentialE (2*(j : ℚ)) G))
    {S : Finset ℕ} (hS : S⊆Finset.range v) (hC : 2*S.card=v+1) :
    traceWeight P r (r-1) (v+1) (insert v S)≤(2/5 : ℚ)*traceWeight P r (r-1) v S := by
  let k := r-S.card
  let H := shiftedNormalized P (r+(r-1))
  have hsV : S.card≤v := by simpa using Finset.card_le_card hS
  have hh : v-S.card<r-1 := by omega
  have hnv : v∉S := fun hv => (Nat.lt_irrefl _) (Finset.mem_range.mp (hS hv))
  have hI : (insert v S).card=S.card+1 := Finset.card_insert_of_notMem hnv
  have hSv : insert v S ⊆ Finset.range (v+1) :=
    Finset.insert_subset_iff.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_self _),
      hS.trans (Finset.range_subset_range.mpr (Nat.le_succ _))⟩
  have HK : 0<k := by dsimp [k]; omega
  have HV : r-1-(v-S.card)=k := by dsimp [k]; omega
  have HF : v+1-(insert v S).card=v-S.card := by rw [hI]; omega
  rw [traceWeight_before_quota hd hs he hS (by omega) hh (by omega),
    traceWeight_before_quota hd hs he hSv (by omega) (by rwa [HF]) (by omega),HF,HV,hI,
    show r-(S.card+1)=k-1 by dsimp [k]; omega]
  change quotaWeight H (k-1) k≤(2/5 : ℚ)*quotaWeight H k k
  have Hleft : quotaWeight H (k-1) k=quotaWeight G (k-1) k :=
    phi_congr_prefix _ _ (fun j hj => hcoeff j (by dsimp [k] at *; omega))
  have Hright : quotaWeight H k k=quotaWeight G k k :=
    phi_congr_prefix _ _ (fun j hj => hcoeff j (by dsimp [k] at *; omega))
  rw [Hleft,Hright]
  have HN := hG
  by_cases hz : 0<quotaWeight G k k
  · exact (div_le_iff₀ hz).mp (quota_middle_pivotal_cap HK HN (hsmooth _ (Nat.sub_le ..)) hz)
  · have H0 : quotaWeight G k k=0 := by
      have hh := quotaWeight_nonneg HN k k
      linarith
    have Hsmall := quota_nextSuccess_uniform_bound HN (b:=k) HK
    rw [H0,mul_zero] at Hsmall
    have Hpos : 0<((k+k : ℕ) : ℚ) := by positivity
    rw [H0,mul_zero]
    exact nonpos_of_mul_nonpos_right Hsmall Hpos

private theorem absentSection_upward_small {U : Finset (Finset ℕ)} {v : ℕ}
    (hu : UpwardIn (Finset.range (v+1)) U) : UpwardIn (Finset.range v) (absentSection U v) := by
  intro S hS T hST hT
  exact Finset.mem_filter.mpr ⟨hu _ (Finset.mem_filter.mp hS).1 _ hST
    (hT.trans (Finset.range_subset_range.mpr (Nat.le_succ _))),fun h => (Nat.lt_irrefl _) (Finset.mem_range.mp (hT h))⟩

/-- The non-uniform layers remain the original shifted sections after
taking upward closure of the retained pivotal seeds. -/
theorem pivotal_frozen_layers {U Q : Finset (Finset ℕ)} {r v : ℕ}
    (hv : v+1≤2*r-2) (hU : U⊆(Finset.range (v+1)).powerset)
    (hup : UpwardIn (Finset.range (v+1)) U) (hs : ShiftedFaces U) (h2 : TwoIntersecting U)
    (hQp : Q⊆pivotalFamily U v) (hQr : ∀ S∈Q,S.card∈pivotalRanks r v)
    (hkeep : ∀ S∈pivotalFamily U v,S.card∈pivotalRanks r v → v+1=r+S.card → S∈Q)
    {i : ℕ} (hiv : i≤v) (hf : r-1≤v-i) :
    ShiftedFaces (rankLayer (stripUpward (absentSection U v∪Q) v) i) := by
  let U₀ := absentSection U v
  let U₁ := presentSection U v
  let W := stripUpward (U₀∪Q) v
  have hUS := absentSection_upward_small hup
  have h01 := absentSection_le_present hU hup
  have Hbase (S : Finset ℕ) (hS : S∈U₀) : S∈W :=
    mem_stripUpward.mpr ⟨absentSection_box hU hS,S,Finset.mem_union.mpr (Or.inl hS),by rfl⟩
  have HQ (S : Finset ℕ) (hS : S∈Q) : S∈W :=
    mem_stripUpward.mpr ⟨(mem_isPivotal.mp (hQp hS)).1,S,Finset.mem_union.mpr (Or.inr hS),by rfl⟩
  by_cases h : r-1=v-i
  · have He : rankLayer W i=rankLayer U₁ i := by
      ext S
      simp only [rankLayer,Finset.mem_filter]
      constructor
      · rintro ⟨hSW,hSi⟩
        obtain ⟨hbox,T,hT,hTS⟩ := mem_stripUpward.mp hSW
        refine ⟨?_,hSi⟩
        rcases Finset.mem_union.mp hT with hT | hT
        · exact h01 (hUS _ hT _ hTS hbox)
        · have HT := (mem_pivotalRanks.mp (hQr T hT)).2.2.2
          have HC := Finset.card_le_card hTS
          have eq : T=S := Finset.eq_of_subset_of_card_le hTS (by omega)
          have hp := hQp hT
          exact eq ▸ (Finset.mem_sdiff.mp hp).1
      · rintro ⟨hS,hSi⟩
        by_cases hS0 : S∈U₀
        · exact ⟨Hbase S hS0,hSi⟩
        · have hSp : S∈pivotalFamily U v := Finset.mem_sdiff.mpr ⟨hS,hS0⟩
          have H1 := pivotal_inter_nonempty h2 (mem_isPivotal.mp hSp) (mem_isPivotal.mp hSp)
          rw [Finset.inter_self] at H1
          have Hrank : S.card∈pivotalRanks r v := mem_pivotalRanks.mpr ⟨H1,by omega,by omega,by omega⟩
          exact ⟨HQ S (hkeep S hSp Hrank (by omega)),hSi⟩
    rw [He]
    intro S hS x y hxy hy hx
    obtain ⟨hSU,hSi⟩ := Finset.mem_filter.mp hS
    apply Finset.mem_filter.mpr
    refine ⟨presentSection_shifted hs _ hSU hxy hy hx,?_⟩
    rw [Finset.card_insert_of_notMem (fun hz => hx (Finset.mem_erase.mp hz).2),
      Finset.card_erase_add_one hy,hSi]
  · have He : rankLayer W i=rankLayer U₀ i := by
      ext S
      simp only [rankLayer,Finset.mem_filter]
      constructor
      · rintro ⟨hSW,hSi⟩
        obtain ⟨hbox,T,hT,hTS⟩ := mem_stripUpward.mp hSW
        refine ⟨?_,hSi⟩
        rcases Finset.mem_union.mp hT with hT | hT
        · exact hUS _ hT _ hTS hbox
        · have HT := (mem_pivotalRanks.mp (hQr T hT)).2.2.2
          have HC := Finset.card_le_card hTS
          omega
      · rintro ⟨hS,hSi⟩
        exact ⟨Hbase S hS,hSi⟩
    rw [He]
    intro S hS x y hxy hy hx
    obtain ⟨hSU,hSi⟩ := Finset.mem_filter.mp hS
    apply Finset.mem_filter.mpr
    refine ⟨absentSection_shifted_box hU hs _ hSU hxy hy hx,?_⟩
    rw [Finset.card_insert_of_notMem (fun hz => hx (Finset.mem_erase.mp hz).2),
      Finset.card_erase_add_one hy,hSi]

set_option maxHeartbeats 650000 in
theorem pivotal_trace_reduction {P U : Finset (Finset ℕ)} {r v : ℕ}
    (hv0 : 4≤v) (hv : v+1≤2*r-2)
    (hd : DownwardFaces P) (hs : ShiftedFaces P) (he : FacesExtendTo P (r+(r-1)))
    {G : ℚ⟦X⟧} (hG : CoeffNN G)
    (hcoeff : ∀ j ≤ r, coeff j (shiftedNormalized P (r+(r-1)))=coeff j G)
    (hsmooth : ∀ j ≤ r, SmoothNN (differentialE (2*(j : ℚ)) G))
    (hU : U⊆(Finset.range (v+1)).powerset) (hup : UpwardIn (Finset.range (v+1)) U)
    (hsU : ShiftedFaces U) (h2 : TwoIntersecting U) :
    ∃ V⊆(Finset.range v).powerset, UpwardIn (Finset.range v) V ∧ ShiftedFaces V ∧ TwoIntersecting V ∧
      traceFamilyMass P r (r-1) (v+1) U≤traceFamilyMass P r (r-1) v V := by
  classical
  let F := (pivotalFamily U v).filter (fun S => S.card∈pivotalRanks r v)
  let f := traceWeight P r (r-1) v
  let g (S : Finset ℕ) := traceWeight P r (r-1) (v+1) (insert v S)
  have HI (S : Finset ℕ) (hS : S∈F) := (Finset.mem_filter.mp hS).2
  have HF (S : Finset ℕ) (hS : S∈F) := mem_isPivotal.mp (Finset.mem_filter.mp hS).1
  have Hg (S : Finset ℕ) (hS : S∈F) : g S≤pivotalCap r v S.card*f S := by
    obtain ⟨h1,h2,h3,h4⟩ := mem_pivotalRanks.mp (HI S hS)
    have H := traceWeight_success_limit hd hs he (k:=r) (b:=r-1) (m:=v)
      (by omega) (HF S hS).1 h3 (by omega)
    have Ha : (((r-S.card : ℕ) : ℚ))=(r : ℚ)-S.card := by rw [Nat.cast_sub h3]
    have Hb : (((r+(r-1)-v : ℕ) : ℚ))=2*(r : ℚ)-v-1 := by
      push_cast [Nat.cast_sub (show v≤ r+(r-1) by omega),Nat.cast_sub (show 1≤ r by omega)]
      ring
    rw [Ha,Hb] at H
    exact H
  obtain ⟨Q,hQ,hpair,hmiddle,hkeep,Hmass⟩ := exists_pivotal_rank_selection hv0 (by omega)
    (fun S hS => (HF S hS).1) HI f g (fun S hS => traceWeight_nonneg _ _ _ _ _) Hg
    (fun S hS H => pivotalTrace_success_central_of_coeff hv hd hs he hG hcoeff hsmooth (HF S hS).1 H)
  let U₀ := absentSection U v
  let W := stripUpward (U₀∪Q) v
  have HQp : Q⊆pivotalFamily U v := hQ.trans (Finset.filter_subset _ _)
  have hW₂ : TwoIntersecting W := twoIntersecting_upwardClosure
    (pivotal_selection_twoIntersecting hsU h2 (fun D hD => mem_isPivotal.mp (HQp hD)) hpair hmiddle)
  have hWbox : W⊆(Finset.range v).powerset := Finset.filter_subset _ _
  let fixed := (Finset.range (v+1)).filter (fun i => r-1≤v-i)
  have hfixed (i : ℕ) (hi : i∈fixed) : ShiftedFaces (rankLayer W i) := by
    obtain ⟨h0,h1⟩ := Finset.mem_filter.mp hi
    exact pivotal_frozen_layers hv hU hup hsU h2 HQp (fun S hS => HI S (hQ hS))
      (fun S hS hR hEq => hkeep S (Finset.mem_filter.mpr ⟨hS,hR⟩) hEq)
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp h0)) h1
  have him (D E : Finset ℕ) (hD : D⊆Finset.range v) (hE : E⊆Finset.range v)
      (hDE : D.card=E.card) (hfix : D.card∉fixed) : f D=f E := by
    have hDv : D.card≤v := by simpa using Finset.card_le_card hD
    have hf' : v-D.card<r-1 := by
      by_contra! h
      exact hfix (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hDv),h⟩)
    by_cases hDr : D.card≤ r
    · have hEr : E.card≤ r := hDE ▸ hDr
      dsimp only [f]
      rw [traceWeight_before_quota hd hs he hD hDr hf' (by omega),
        traceWeight_before_quota hd hs he hE hEr (by rwa [← hDE]) (by omega),hDE]
    · dsimp only [f]
      rw [traceWeight_eq_zero_of_card (by omega : r<D.card),
        traceWeight_eq_zero_of_card (by omega : r<E.card)]
  obtain ⟨V,hV,hVu,hsV,hV₂,_,hwV⟩ :=
    exists_weight_preserving_shifted_upward fixed f hWbox (stripUpward_upward _ _) hW₂ hfixed him
  have HFmass : (∑ S ∈ pivotalFamily U v,g S)=∑ S ∈ F,g S := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro S hS hn
    obtain ⟨hbox,hSU,hnot⟩ := mem_isPivotal.mp hS
    have hC : 1≤S.card := by simpa using pivotal_inter_nonempty h2 (mem_isPivotal.mp hS) (mem_isPivotal.mp hS)
    have hvC : S.card≤v := by simpa using Finset.card_le_card hbox
    have hSr : S.card∉pivotalRanks r v := fun h => hn (Finset.mem_filter.mpr ⟨hS,h⟩)
    have hnv : v∉S := fun hz => (Nat.lt_irrefl _) (Finset.mem_range.mp (hbox hz))
    have HS : (insert v S).card=S.card+1 := Finset.card_insert_of_notMem hnv
    by_cases hc : S.card≤ r
    · have hx : r-1<v+1-(insert v S).card := by
        by_contra! H
        exact hSr (mem_pivotalRanks.mpr ⟨hC,hvC,hc,by omega⟩)
      exact traceWeight_eq_zero_of_failures (by omega) hx
    · exact traceWeight_eq_zero_of_card (by omega : r<(insert v S).card)
  have hwsub : U₀∪Q⊆W := by
    intro D hD
    have hb : D⊆Finset.range v := by
      rcases Finset.mem_union.mp hD with hD | hD
      · exact absentSection_box hU hD
      · exact (mem_isPivotal.mp (HQp hD)).1
    exact mem_stripUpward.mpr ⟨hb,D,hD,by rfl⟩
  have Hdis : Disjoint U₀ Q := by
    apply Finset.disjoint_left.mpr
    intro S hS hSq
    exact (Finset.mem_sdiff.mp (HQp hSq)).2 hS
  refine ⟨V,hV,hVu,hsV,hV₂,?_⟩
  calc
    _ = traceFamilyMass P r (r-1) v U₀+∑ S ∈ F,g S := by
      rw [traceFamilyMass_pivotal_split hU hup]
      change _+∑ S ∈ pivotalFamily U v,g S=_+_
      rw [HFmass]
    _ ≤ traceFamilyMass P r (r-1) v (U₀∪Q) := by
      unfold traceFamilyMass
      rw [Finset.sum_union Hdis]
      change (∑ S ∈ U₀,f S)+(∑ S ∈ F,g S) ≤ (∑ S ∈ U₀,f S)+(∑ S ∈ Q,f S)
      exact add_le_add_right Hmass (∑ S ∈ U₀,f S)
    _ ≤ traceFamilyMass P r (r-1) v W := traceFamilyMass_mono hwsub
    _ = _ := hwV.symm

#print axioms pivotal_trace_reduction

end HTTrees
