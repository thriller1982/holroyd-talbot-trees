module

public import HTTrees.AtomicAlternatingEndpoint
public import HTTrees.AtomicComplementaryQuota

@[expose] public section

namespace HTTrees.ForestAnalytic

open PowerSeries
open scoped PowerSeries

private theorem complementary_sum_le_max (a b A B : ℚ)
    (ha : 0≤a) (hb : 0≤b) (hA : a≤A) (hB : b≤B)
    (h : a*B+A*b≤A*B) : a+b≤max A B := by
  rcases le_total A B with hAB|hBA
  · rw [max_eq_right hAB]
    by_contra! hh
    have hpos : 0<A := by
      by_contra! hA'
      have hzero : a=0 := by linarith
      linarith
    have E := mul_le_mul_of_nonneg_left hAB ha
    nlinarith only [E,h,mul_pos hpos (show 0<a+b-B by linarith)]
  · rw [max_eq_left hBA]
    by_contra! hh
    have hpos : 0<B := by
      by_contra! hB'
      have hzero : b=0 := by linarith
      linarith
    have E := mul_le_mul_of_nonneg_right hBA hb
    nlinarith only [E,h,mul_pos hpos (show 0<a+b-A by linarith)]

noncomputable def singlePairPrefix (H K : ℚ⟦X⟧) (m : ℕ) : ℚ :=
  quotaWeight H m (m+2) + quotaWeight K m (m+1)

noncomputable def singleAltBound (H K : ℚ⟦X⟧) : ℕ → ℕ → ℚ
  | m, 0 => quotaWeight H m (m+1)
  | 0, _+1 => quotaWeight H 0 1
  | m+1, d+1 => singlePairPrefix H K m + singleAltBound H K m d

theorem single_cut_right_right (H : ℚ⟦X⟧) (m : ℕ) {s : ℚ}
    (hs : 3/4≤s) :
    atomicQuotaMass H (m+1) (m+2) s =
      quotaWeight H m (m+2)+quotaWeight H m (m+1)+atomicQuotaMass H (m+1) m (4*s-3) := by
  have E := atomicQuotaMass_right_rescale H m (m+1) (s:=2*s-1) (by linarith)
  have F := atomicQuotaMass_right_rescale H m m (s:=4*s-3) (by linarith)
  rw [show (1+(2*s-1))/2=s by ring] at E
  rw [show (1+(4*s-3))/2=2*s-1 by ring] at F
  rw [E,F]
  ring

theorem single_cut_left_left (K : ℚ⟦X⟧) (m : ℕ) {s : ℚ}
    (hs : 3/4≤s) :
    atomicQuotaMass K (m+2) (m+1) (1-s) =
      atomicQuotaMass K m (m+1) (1-(4*s-3)) := by
  rw [show 1-s=((1-(4*s-3))/2)/2 by ring,
    atomicQuotaMass_left_rescale K (m+1) m (by linarith),
    atomicQuotaMass_left_rescale K m m (by linarith)]

theorem single_cut_high (H K : ℚ⟦X⟧) (m : ℕ) {s : ℚ}
    (hH : ∀ i≤m+1, 0≤coeff i H) (hK : ∀ i≤m+2, 0≤coeff i K)
    (hs : 3/4≤s) (hs' : s≤1) :
    atomicQuotaMass H (m+1) (m+2) s + atomicQuotaMass K (m+2) (m+1) (1-s) ≤
      max (quotaWeight H (m+1) (m+2))
        (quotaWeight H m (m+2)+quotaWeight H m (m+1)+quotaWeight K m (m+1)) := by
  rw [single_cut_right_right H m hs,single_cut_left_left K m hs]
  have hr : 0≤4*s-3 ∧ 4*s-3≤1 := ⟨by linarith, by linarith⟩
  have E := atomicQuotaMass_complement (p:=m+1) (q:=m) (p':=m) (q':=m+1)
    hH (fun i hi => hK i (by omega)) hr le_rfl le_rfl
  have boundsH := atomicQuotaMass_bounds_prefix (q:=m) hH (4*s-3)
  have boundsK := atomicQuotaMass_bounds_prefix (p:=m) (q:=m+1) (H:=K)
    (fun i hi => hK i (by omega)) (1-(4*s-3))
  have C := complementary_sum_le_max _ _ _ _ boundsH.1 boundsK.1 boundsH.2 boundsK.2 E
  have M := add_le_add_left C (quotaWeight H m (m+2)+quotaWeight H m (m+1))
  rw [max_add] at M
  simp only [add_comm _ (quotaWeight H m (m+2)+quotaWeight H m (m+1))] at M
  have eqH : quotaWeight H m (m+2)+quotaWeight H m (m+1)+quotaWeight H (m+1) m =
      quotaWeight H (m+1) (m+2) := by
    have E₀ := quotaWeight_split H m (m+1)
    have E₁ := quotaWeight_split H m m
    linarith only [E₀,E₁]
  rw [eqH] at M
  linarith only [M]

/-- At the high cut the two complementary atomic laws are bounded
by one of the finite alternating vertex comparison expressions. -/
theorem single_cut_alternating_bound (H K : ℚ⟦X⟧) (m : ℕ) {s : ℚ}
    (hH : ∀ i≤m, 0≤coeff i H) (hK : ∀ i≤m+1, 0≤coeff i K)
    (hs : 2/3≤s) (hs' : s≤1) :
    ∃ d≤m, atomicQuotaMass H m (m+1) s + atomicQuotaMass K (m+1) m (1-s) ≤
      singleAltBound H K m d := by
  induction m generalizing s with
  | zero =>
    refine ⟨0,le_rfl,?_⟩
    rw [atomicQuotaMass_zero_success]
    have E : atomicQuotaMass K 1 0 (1-s)=0 := by
      have h0 : ¬1≤(2:ℚ)*(1-s) := by linarith
      have h1 : ¬1≤1-s := by linarith
      norm_num [atomicQuotaMass,Finset.sum_range_succ,atomicQuotaLayer,h0,h1]
    rw [E,add_zero,singleAltBound,quotaWeight]
    norm_num [phi,Finset.sum_range_one]
    split <;> first | rfl | simpa [coeff_zero_eq_constantCoeff] using hH 0 le_rfl
  | succ m ih =>
    by_cases h : s<3/4
    · have h₀ : 0≤4*s-2 := by linarith
      have h₁ : 4*s-2≤1 := by linarith
      have EQ : s=(2+(4*s-2))/4 := by ring
      have R := atomicQuotaMass_pair_right_left H m m h₀ h₁
      have L := atomicQuotaMass_pair_left_right K m m h₀ h₁
      rw [← EQ] at R L
      have D := ih (fun i hi => hH i (by omega)) (fun i hi => hK i (by omega))
        (s:=4*s-2) (by linarith) h₁
      obtain ⟨d,hd,hD⟩ := D
      refine ⟨d+1,by omega,?_⟩
      rw [R,L,singleAltBound,singlePairPrefix]
      linarith only [hD]
    · have E := single_cut_high H K m hH hK (by linarith) hs'
      rcases le_total (quotaWeight H (m+1) (m+2))
          (quotaWeight H m (m+2)+quotaWeight H m (m+1)+quotaWeight K m (m+1)) with hh|hh
      · refine ⟨1,by omega,?_⟩
        rw [max_eq_right hh] at E
        rw [singleAltBound,singleAltBound,singlePairPrefix]
        linarith only [E]
      · rw [max_eq_left hh] at E
        exact ⟨0,by omega,E⟩

#print axioms single_cut_high
#print axioms single_cut_alternating_bound

end HTTrees.ForestAnalytic
