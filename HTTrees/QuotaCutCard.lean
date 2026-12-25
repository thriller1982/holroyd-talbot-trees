module

public import HTTrees.QuotaCutMass

@[expose] public section

namespace HTTrees

theorem exists_cutLayer_eq {n k : ℕ} {U : Finset (Finset (Fin n))} (hU : LexInitial U k) :
    ∃ t≤2^n, cutLayer n k t=U := by
  classical
  by_cases h : U.Nonempty
  · obtain ⟨A,hA,hmax⟩ := Finset.exists_max_image U (fun A => (faceIndex A).val) h
    let t := (faceIndex A).val+1
    refine ⟨t,Nat.succ_le_of_lt (faceIndex A).isLt,?_⟩
    ext B
    rw [mem_cutLayer]
    constructor
    · rintro ⟨hB,hBt⟩
      have H : (faceIndex B).val≤(faceIndex A).val := Nat.lt_succ_iff.mp hBt
      rcases lt_or_eq_of_le H with hl | he
      · exact hU.2 A hA B hB (faceIndex_lt_iff.mp hl)
      · exact faceIndex_injective n (Fin.ext he) ▸ hA
    · exact fun hB => ⟨hU.1 hB,Nat.lt_succ_of_le (hmax _ hB)⟩
  · refine ⟨0,Nat.zero_le _,?_⟩
    have H := Finset.not_nonempty_iff_eq_empty.mp h
    ext B
    simp [H,mem_cutLayer]

theorem exists_cutLayer_card {n k u : ℕ} (hk : k≤n) (hu : u≤n.choose k) :
    ∃ t≤2^n,(cutLayer n k t).card=u := by
  obtain ⟨U,hUc,hU⟩ := exists_lex_initial_card hk hu
  obtain ⟨t,ht,h⟩ := exists_cutLayer_eq hU
  exact ⟨t,ht,h ▸ hUc⟩

/-- Complementary rank and complementary dyadic cut partition the full layer. -/
theorem cutLayer_complement_card {n k t : ℕ} (hk : k≤n) (ht : t≤2^n) :
    (cutLayer n k t).card+(cutLayer n (n-k) (2^n-t)).card=n.choose k := by
  classical
  let R : Finset (Finset (Fin n)) := Finset.univ.powersetCard k
  let L := cutLayer n k t
  let M := cutLayer n (n-k) (2^n-t)
  have he : M.image (fun A => Aᶜ)=R\L := by
    ext A
    rw [Finset.mem_image,Finset.mem_sdiff]
    constructor
    · rintro ⟨B,hB,rfl⟩
      obtain ⟨hBk,hBt⟩ := mem_cutLayer.mp hB
      have Hk : Bᶜ.card=k := by rw [Finset.card_compl,Fintype.card_fin,hBk]; omega
      refine ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,Hk⟩,?_⟩
      intro hBl
      have Hl := (mem_cutLayer.mp hBl).2
      have Hc := faceIndex_complement B
      omega
    · rintro ⟨hA,hAn⟩
      have hAk := (Finset.mem_powersetCard.mp hA).2
      refine ⟨Aᶜ,mem_cutLayer.mpr ⟨by rw [Finset.card_compl,Fintype.card_fin,hAk],?_⟩,compl_compl _⟩
      have HT : t≤(faceIndex A).val := by
        by_contra! h
        exact hAn (mem_cutLayer.mpr ⟨hAk,h⟩)
      have HC := faceIndex_complement A
      omega
  have HC : (R\L).card=M.card := by
    rw [← he,Finset.card_image_of_injective _ compl_injective]
  have hL : L⊆R := fun A hA => Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,(mem_cutLayer.mp hA).1⟩
  have Hc := Finset.card_sdiff_of_subset hL
  have H := Finset.card_le_card hL
  have Hr : R.card=n.choose k := by simp [R]
  change L.card+M.card=n.choose k
  omega

#print axioms cutLayer_complement_card

end HTTrees
