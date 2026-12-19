module

public import HTTrees.PivotalSections
public import HTTrees.CrossPrefix
public import HTTrees.CappedPrefixProjection

@[expose] public section

namespace HTTrees

/-- All subsets of the short interval that dominate the trace of
at least one of the source sets. This is the upward, shifted closure
needed by the two-intersection reduction. -/
noncomputable def dominatingTraceFamily (P : Finset (Finset ℕ)) (m : ℕ) :
    Finset (Finset ℕ) := by
  classical
  exact (Finset.range m).powerset.filter (fun S =>
    ∃ A ∈ P, PrefixDominates S (A ∩ Finset.range m))

theorem mem_dominatingTraceFamily {P : Finset (Finset ℕ)} {m : ℕ} {S : Finset ℕ} :
    S ∈ dominatingTraceFamily P m ↔
      S ⊆ Finset.range m ∧ ∃ A ∈ P, PrefixDominates S (A ∩ Finset.range m) := by
  classical
  simp [dominatingTraceFamily]

theorem prefixCount_trace {A : Finset ℕ} {m n : ℕ} (hmn : n ≤ m) :
    prefixCount (A ∩ Finset.range m) n = prefixCount A n := by
  unfold prefixCount
  rw [Finset.inter_assoc,Finset.inter_eq_right.mpr (Finset.range_subset_range.mpr hmn)]

theorem prefixDominates_shift {S : Finset ℕ} {x y : ℕ} (hxy : x < y) (hy : y ∈ S) (hx : x ∉ S) :
    PrefixDominates (insert x (S.erase y)) S := by
  intro n
  by_cases hn : y < n
  · have H : insert x (S.erase y) ∩ Finset.range n =
        insert x ((S ∩ Finset.range n).erase y) := by
      ext z
      simp only [Finset.mem_inter,Finset.mem_insert,Finset.mem_erase,Finset.mem_range]
      constructor
      · rintro ⟨rfl | ⟨hzy,hzs⟩,hzn⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hzy,hzs,hzn⟩
      · rintro (rfl | ⟨hzy,hzs,hzn⟩)
        · exact ⟨Or.inl rfl,hxy.trans hn⟩
        · exact ⟨Or.inr ⟨hzy,hzs⟩,hzn⟩
    unfold prefixCount
    rw [H,Finset.card_insert_of_notMem (by simp [hx]),Finset.card_erase_add_one
      (Finset.mem_inter.mpr ⟨hy,Finset.mem_range.mpr hn⟩)]
  · apply Finset.card_le_card
    intro z hz
    obtain ⟨hzS,hzn⟩ := Finset.mem_inter.mp hz
    exact Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem
      (Finset.mem_erase.mpr ⟨fun h => hn (h ▸ Finset.mem_range.mp hzn),hzS⟩),hzn⟩

theorem dominatingTraceFamily_shifted (P : Finset (Finset ℕ)) (m : ℕ) :
    ShiftedFaces (dominatingTraceFamily P m) := by
  intro S hS x y hxy hy hx
  obtain ⟨hsub,A,hA,hDom⟩ := mem_dominatingTraceFamily.mp hS
  apply mem_dominatingTraceFamily.mpr
  refine ⟨?_,A,hA,fun n => (hDom n).trans (prefixDominates_shift hxy hy hx n)⟩
  apply Finset.insert_subset_iff.mpr
  exact ⟨Finset.mem_range.mpr (hxy.trans (Finset.mem_range.mp (hsub hy))),
    (Finset.erase_subset _ _).trans hsub⟩

theorem dominatingTraceFamily_upward (P : Finset (Finset ℕ)) (m : ℕ)
    {A B : Finset ℕ} (hA : A ∈ dominatingTraceFamily P m) (hAB : A ⊆ B)
    (hB : B ⊆ Finset.range m) : B ∈ dominatingTraceFamily P m := by
  obtain ⟨_,S,hs,hDom⟩ := mem_dominatingTraceFamily.mp hA
  exact mem_dominatingTraceFamily.mpr ⟨hB,S,hs,fun n =>
    (hDom n).trans (Finset.card_le_card (Finset.inter_subset_inter hAB (by rfl)))⟩

theorem prefixCount_pair_bound (A B : Finset ℕ) (n : ℕ) :
    prefixCount A n + prefixCount B n ≤ n+(A∩B).card := by
  let R := Finset.range n
  have H := Finset.card_union_add_card_inter (A∩R) (B∩R)
  have hc : ((A∩R)∪(B∩R)).card ≤ n := by
    simpa [R] using Finset.card_le_card
      (Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right : (A∩R)∪(B∩R) ⊆ R)
  have hi := Finset.card_le_card (Finset.inter_subset_inter
    (Finset.inter_subset_left : A∩R ⊆ A) (Finset.inter_subset_left : B∩R ⊆ B))
  change (A∩R).card+(B∩R).card ≤ n+(A∩B).card
  omega

/-- Cutting to 2r−2 coordinates and taking the shifted upward closure
does not destroy two-intersection. -/
theorem dominatingTraceFamily_twoIntersecting {P : Finset (Finset ℕ)} {r : ℕ}
    (hs : ShiftedFaces P) (hP : TwoIntersecting P) (hr : ∀ A ∈ P,A.card=r) :
    TwoIntersecting (dominatingTraceFamily P (2*r-2)) := by
  intro S hS T hT
  obtain ⟨_,A,hA,hdomA⟩ := mem_dominatingTraceFamily.mp hS
  obtain ⟨_,B,hB,hdomB⟩ := mem_dominatingTraceFamily.mp hT
  obtain ⟨n,hn⟩ := cross_prefix_witness hs 2 hP hA hB
  have Hna : prefixCount A n ≤ r := (Finset.card_le_card Finset.inter_subset_left).trans_eq (hr A hA)
  have Hnb : prefixCount B n ≤ r := (Finset.card_le_card Finset.inter_subset_left).trans_eq (hr B hB)
  have Hn : n ≤ 2*r-2 := by omega
  have Ha := hdomA n
  have Hb := hdomB n
  rw [prefixCount_trace Hn] at Ha Hb
  have HI := prefixCount_pair_bound S T n
  omega

theorem cappedTrace_mem_dominatingTraceFamily {P : Finset (Finset ℕ)} {A : Finset ℕ}
    (hA : A ∈ P) {k b m : ℕ} (hm : m ≤ k+b) :
    cappedProjection A k b ∩ Finset.range m ∈ dominatingTraceFamily P m := by
  apply mem_dominatingTraceFamily.mpr
  refine ⟨Finset.inter_subset_right,A,hA,?_⟩
  intro n
  by_cases h : n ≤ m
  · rw [prefixCount_trace h,prefixCount_trace h,prefixCount_cappedProjection (h.trans hm)]
    exact le_max_left _ _
  · have K (B : Finset ℕ) : prefixCount (B ∩ Finset.range m) n = prefixCount B m := by
      rw [prefixCount_full (Finset.inter_subset_right.trans (Finset.range_subset_range.mpr (by omega)))]
      rfl
    rw [K,K,prefixCount_cappedProjection hm]
    exact le_max_left _ _

#print axioms dominatingTraceFamily_twoIntersecting
#print axioms cappedTrace_mem_dominatingTraceFamily

end HTTrees
