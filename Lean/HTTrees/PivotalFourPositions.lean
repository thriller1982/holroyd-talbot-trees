module

public import HTTrees.PivotalSectionsMass
public import HTTrees.PivotalRatioBound
public import HTTrees.PivotalRetention
public import HTTrees.OrdinaryShift

@[expose] public section

namespace HTTrees

open PowerSeries ForestAnalytic
open scoped PowerSeries

theorem traceFamilyMass_as_count (P U : Finset (Finset ℕ)) (k b m : ℕ) :
    traceFamilyMass P k b m U =
      ((((shiftedRank P k).filter (fun A => cappedProjection A k b∩Finset.range m∈U)).card) : ℚ) := by
  classical
  let f (A : Finset ℕ) := cappedProjection A k b∩Finset.range m
  let X := (shiftedRank P k).filter (fun A => f A∈U)
  have H (A : Finset ℕ) (hA : A∈X) : f A∈U := (Finset.mem_filter.mp hA).2
  have HC := Finset.sum_fiberwise_of_maps_to H (fun _ => (1:ℚ))
  simp only [Finset.sum_const,nsmul_eq_mul,mul_one] at HC
  change _=(X.card : ℚ)
  rw [← HC]
  apply Finset.sum_congr rfl
  intro S hS
  have HH : X.filter (fun A => f A=S)=(shiftedRank P k).filter (fun A => f A=S) := by
    ext A
    simp only [X,Finset.mem_filter]
    constructor
    · exact fun ⟨⟨hA,_⟩,h⟩ => ⟨hA,h⟩
    · exact fun ⟨hA,h⟩ => ⟨⟨hA,h.symm ▸ hS⟩,h⟩
  rw [HH]
  rfl

theorem traceFamilyMass_le_prefix_pair {P U : Finset (Finset ℕ)} {k b : ℕ}
    (h : ∀ S∈U, Finset.range 2⊆S) :
    traceFamilyMass P k b 4 U≤traceWeight P k b 2 (Finset.range 2) := by
  rw [traceFamilyMass_as_count,traceWeight]
  exact_mod_cast Finset.card_le_card (show
    ((shiftedRank P k).filter (fun A => cappedProjection A k b∩Finset.range 4∈U)) ⊆
      ((shiftedRank P k).filter (fun A => cappedProjection A k b∩Finset.range 2=Finset.range 2)) from by
    intro A hA
    obtain ⟨hA,hU⟩ := Finset.mem_filter.mp hA
    exact Finset.mem_filter.mpr ⟨hA,Finset.inter_eq_right.mpr ((h _ hU).trans Finset.inter_subset_left)⟩)

theorem shifted_pair_lowest {U : Finset (Finset ℕ)} (hs : ShiftedFaces U)
    {A : Finset ℕ} (hA : A∈U) (hAc : A.card=2) : Finset.range 2∈U := by
  apply mem_of_prefixDominates hs hA (by simpa using hAc.symm)
  intro n
  by_cases hn : n≤2
  · unfold prefixCount
    rw [Finset.inter_eq_right.mpr (Finset.range_subset_range.mpr hn),Finset.card_range]
    exact prefixCount_le_prefix_length A n
  · rw [prefixCount_full (Finset.range_subset_range.mpr (by omega : 2≤n)),Finset.card_range]
    exact (Finset.card_le_card Finset.inter_subset_left).trans_eq hAc

theorem traceWeight_before_quota_phi {P : Finset (Finset ℕ)} {r b m : ℕ} {S : Finset ℕ}
    (hd : DownwardFaces P) (hs : ShiftedFaces P) (he : FacesExtendTo P (r+b))
    (hS : S⊆Finset.range m) (hf : m-S.card<b) (hm : m≤ r+b) :
    traceWeight P r b m S =
      phi r (r+b) ((X^S.card*(1-X)^(m-S.card))*shiftedNormalized P (r+b)) := by
  by_cases hk : S.card≤ r
  · rw [traceWeight_before_quota hd hs he hS hk hf hm,phi_pow_prefix _ r b hk hf.le]
  · rw [traceWeight_eq_zero_of_card (by omega : r<S.card),
      mul_assoc,phi_X_pow_zero_of_lt (by omega : r<S.card)]

/-- On four positions a two-intersecting shifted family either requires
the initial pair or is contained in the four triples and the full set. -/
theorem pivotalFourPositions_bound {P U : Finset (Finset ℕ)} {r : ℕ} (hr : 3≤ r)
    (hd : DownwardFaces P) (hs : ShiftedFaces P) (he : FacesExtendTo P (r+(r-1)))
    (hbox : U⊆(Finset.range 4).powerset) (hsU : ShiftedFaces U) (h2 : TwoIntersecting U) :
    traceFamilyMass P r (r-1) 4 U ≤
      max (phi r (2*r-1) (X^2*shiftedNormalized P (2*r-1)))
        (phi r (2*r-1) (pivotalFour*shiftedNormalized P (2*r-1))) := by
  classical
  let b := r-1
  let H := shiftedNormalized P (r+b)
  have hM : r+b=2*r-1 := by dsimp [b]; omega
  by_cases h : ∃ S∈U,S.card=2
  · obtain ⟨S,hS,hSc⟩ := h
    have H₀ := shifted_pair_lowest hsU hS hSc
    have hpair := twoIntersecting_pair_subset h2 H₀ (Finset.card_range 2)
    apply le_trans (traceFamilyMass_le_prefix_pair hpair)
    rw [traceWeight_before_quota_phi hd hs he (by rfl : Finset.range 2⊆Finset.range 2)
      (by rw [Finset.card_range]; dsimp [b]; omega) (by omega),Finset.card_range,
      Nat.sub_self,pow_zero,mul_one,hM]
    exact le_max_left _ _
  · let V := (Finset.range 4).powerset.filter (fun S => 3≤S.card)
    have hUV : U⊆V := by
      intro S hS
      have hh := h2 S hS S hS
      rw [Finset.inter_self] at hh
      have hne : S.card≠2 := fun he => h ⟨S,hS,he⟩
      exact Finset.mem_filter.mpr ⟨hbox hS,by omega⟩
    have hV : V=(Finset.range 4).powersetCard 3 ∪ {Finset.range 4} := by
      ext S
      simp only [V,Finset.mem_union,Finset.mem_filter,Finset.mem_powerset,Finset.mem_powersetCard,Finset.mem_singleton]
      constructor
      · rintro ⟨hsub,hc⟩
        by_cases hd : S.card=3
        · exact Or.inl ⟨hsub,hd⟩
        · exact Or.inr (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_range]; omega))
      · rintro (⟨hsub,hc⟩ | rfl)
        · exact ⟨hsub,by omega⟩
        · simp
    have hdV : Disjoint ((Finset.range 4).powersetCard 3) ({Finset.range 4} : Finset (Finset ℕ)) := by
      apply Finset.disjoint_left.mpr
      intro S hS hS'
      obtain rfl := Finset.mem_singleton.mp hS'
      have H := (Finset.mem_powersetCard.mp hS).2
      simp at H
    have Ht : traceFamilyMass P r b 4 V=phi r (2*r-1) (pivotalFour*shiftedNormalized P (2*r-1)) := by
      change traceFamilyMass P r b 4 V=_
      unfold traceFamilyMass
      rw [hV,Finset.sum_union hdV,Finset.sum_singleton]
      have H3 (S : Finset ℕ) (hS : S∈(Finset.range 4).powersetCard 3) :
          traceWeight P r b 4 S = phi r (r+b) ((X^3*(1-X))*H) := by
        obtain ⟨hb,hk⟩ := Finset.mem_powersetCard.mp hS
        rw [traceWeight_before_quota_phi hd hs he hb (by rw [hk]; dsimp [b]; omega)
          (by omega),hk,show 4-3=1 by decide,pow_one]
      have H4 : traceWeight P r b 4 (Finset.range 4) = phi r (r+b) (X^4*H) := by
        rw [traceWeight_before_quota_phi hd hs he (by rfl : Finset.range 4⊆Finset.range 4)
          (by rw [Finset.card_range]; dsimp [b]; omega) (by omega),
          Finset.card_range,Nat.sub_self,pow_zero,mul_one]
      rw [Finset.sum_congr rfl H3,Finset.sum_const,Finset.card_powersetCard,Finset.card_range,nsmul_eq_mul,
        H4,← hM]
      have HH : pivotalFour*H = C 4*((X^3*(1-X))*H)+X^4*H := by
        unfold pivotalFour
        have E : (C (4:ℚ) : ℚ⟦X⟧)=C (3:ℚ)+1 := by
          rw [show (4:ℚ)=3+1 by norm_num,map_add,map_one]
        rw [E]
        ring
      rw [HH,phi_add,phi_C_mul]
      norm_num
    exact (traceFamilyMass_mono hUV).trans (Ht.le.trans (le_max_right _ _))

#print axioms pivotalFourPositions_bound

end HTTrees
