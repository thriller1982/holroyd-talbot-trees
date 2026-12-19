module

public import HTTrees.SpectralProjectionWeights
public import HTTrees.SpectralOneIntersection

@[expose] public section

namespace HTTrees

open scoped BigOperators

theorem initial_face_mem {P : Finset (Finset ℕ)} (hP : ShiftedFaces P)
    {A : Finset ℕ} (hA : A∈P) : Finset.range A.card∈P := by
  apply mem_of_prefixDominates hP hA (Finset.card_range _)
  intro n
  have E : Finset.range A.card ∩ Finset.range n=Finset.range (min A.card n) := by
    ext x
    simp [lt_min_iff]
  have h₁ : prefixCount A n  ≤  A.card := Finset.card_le_card Finset.inter_subset_left
  have h₂ : prefixCount A n  ≤  n := by
    simpa [prefixCount] using Finset.card_le_card (Finset.inter_subset_right (s₁:=A) (s₂:=Finset.range n))
  simp only [prefixCount,E,Finset.card_range]
  exact le_min h₁ h₂

theorem spectralProjection_nonempty_zero {P : Finset (Finset ℕ)} (hP : ShiftedFaces P)
    (hN : P.Nonempty) {q s : ℕ} (hq : q ≤ 2*s) (hRank : ∀ A∈P,A.card=q) :
    (spectralProjection P q s 0).Nonempty := by
  obtain ⟨A,hA⟩ := hN
  have E := initial_face_mem hP hA
  rw [hRank A hA] at E
  refine ⟨Finset.range q,spectralProjection_mem.mpr ⟨?_,?_⟩⟩
  · exact Finset.mem_powersetCard.mpr ⟨Finset.range_subset_range.mpr (by simpa using hq),by simp⟩
  · simpa [spectralTail] using E

theorem spectralProjection_subset_slice (P : Finset (Finset ℕ)) (q s j : ℕ) :
    spectralProjection P q s j⊆(Finset.range (2*s-j)).powersetCard (q-j) :=
  fun _ h=> (spectralProjection_mem.mp h).1

theorem boundary_projected_proper (U : Finset ℕ) (s : ℕ) (hs : 0<s) (hU : U.card=2*s)
    (A H J : Finset (Finset ℕ)) (aN : A.Nonempty) (hN : H.Nonempty∨J.Nonempty)
    (aS : A⊆U.powersetCard s) (hS : H⊆U.powersetCard s) (jS : J⊆U.powersetCard (s+1))
    (crossH : ∀ a∈A, ∀ b∈H, 1 ≤ (a∩b).card)
    (crossJ : ∀ a∈A, ∀ b∈J, 2 ≤ (a∩b).card) :
    A.card<(U.powersetCard s).card ∧ H.card<(U.powersetCard s).card ∧ J.card<(U.powersetCard (s+1)).card := by
  have complement (B : Finset ℕ) (hB : B∈U.powersetCard s) :
      U\B∈U.powersetCard s ∧ Disjoint B (U\B) := by
    obtain ⟨hbU,hb⟩ := Finset.mem_powersetCard.mp hB
    refine ⟨Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset,?_⟩,Finset.disjoint_sdiff⟩
    rw [Finset.card_sdiff_of_subset hbU,hU,hb]
    omega
  have one (B : Finset ℕ) {q k : ℕ} (hB : B∈U.powersetCard q) (hq : 0<q) (hk : k+q=2*s+1) :
      ∃ C∈U.powersetCard k, (B∩C).card=1 := by
    obtain ⟨hbU,hb⟩ := Finset.mem_powersetCard.mp hB
    have H := one_intersection_slice_card U B k hbU (by omega)
    have E : ((U.powersetCard k).filter (fun C=>(B∩C).card=1)).Nonempty :=
      Finset.card_pos.mp (H.symm ▸ (hb.symm ▸ hq))
    obtain ⟨C,hC⟩ := E
    exact ⟨C,(Finset.mem_filter.mp hC).1,(Finset.mem_filter.mp hC).2⟩
  refine ⟨?_,?_,?_⟩
  · by_contra! h
    have full := Finset.eq_of_subset_of_card_le aS h
    rcases hN with ⟨B,hB⟩|⟨B,hB⟩
    · obtain ⟨c,dis⟩ := complement B (hS hB)
      have V := crossH _ (full.symm ▸ c) B hB
      simp [Finset.disjoint_iff_inter_eq_empty.mp dis.symm] at V
    · obtain ⟨C,hC,E⟩ := one B (jS hB) (by omega) (by omega : s+(s+1)=2*s+1)
      have V := crossJ C (full.symm ▸ hC) B hB
      rw [Finset.inter_comm,E] at V
      omega
  · by_contra! h
    have full := Finset.eq_of_subset_of_card_le hS h
    obtain ⟨B,hB⟩ := aN
    obtain ⟨c,dis⟩ := complement B (aS hB)
    have V := crossH B hB _ (full.symm ▸ c)
    simp [Finset.disjoint_iff_inter_eq_empty.mp dis] at V
  · by_contra! h
    have full := Finset.eq_of_subset_of_card_le jS h
    obtain ⟨B,hB⟩ := aN
    obtain ⟨C,hC,E⟩ := one B (aS hB) hs (by omega : (s+1)+s=2*s+1)
    have V := crossJ B hB C (full.symm ▸ hC)
    omega

theorem spectralDensity_lt_one_of_zero {P : Finset (Finset ℕ)} (hP : ShiftedFaces P)
    {s q j : ℕ} (hs : 2 ≤ s) (hq : q ≤ s+1) (hj : j ≤ q)
    (h : (spectralProjection P q s 0).card < ((Finset.range (2*s)).powersetCard q).card) :
    spectralDensity P q s j<1 := by
  apply lt_of_le_of_lt (spectralDensity_antiOn hP hs hq (by omega : 0 ≤ j) hj)
  have hc : (spectralProjection P q s 0).card<(2*s).choose q := by
    rwa [Finset.card_powersetCard,Finset.card_range] at h
  have hd : (0:ℚ)<(2*s).choose q := by exact_mod_cast Nat.choose_pos (show q ≤ 2*s by omega)
  simp only [spectralDensity,Nat.sub_zero]
  exact (div_lt_one hd).mpr (by exact_mod_cast hc)

#print axioms boundary_projected_proper
end HTTrees
