module

public import HTTrees.GraphFacts

@[expose] public section

namespace HTTrees

variable {V : Type*} [DecidableEq V]

/-- Maximal independence in the induced domain, represented by
independence and domination within that domain. -/
def MaximalIn (G : SimpleGraph V) (D s : Finset V) : Prop :=
  s ⊆ D ∧ Independent G s ∧ ∀ x ∈ D, x ∉ s → ∃ y ∈ s, G.Adj x y

theorem independent_insert_iff {G : SimpleGraph V} {s : Finset V} {x : V} :
    Independent G (insert x s) ↔ Independent G s ∧ ∀ y ∈ s, ¬ G.Adj x y := by
  change ((↑(insert x s) : Set V)).Pairwise _ ↔ _
  rw [Finset.coe_insert, Set.pairwise_insert]
  refine ⟨fun ⟨hs,h⟩ => ⟨hs, ?_⟩, fun ⟨hs,h⟩ => ⟨hs, ?_⟩⟩
  · intro y hy
    by_cases he : x = y
    · simp [he]
    · exact (h y hy he).1
  · intro y hy _
    exact ⟨h y hy, fun h' => h y hy h'.symm⟩

theorem MaximalIn.isMaximal {G : SimpleGraph V} {D s : Finset V} (hs : MaximalIn G D s)
    {t : Finset V} (htD : t ⊆ D) (htI : Independent G t) (hst : s ⊆ t) : t ⊆ s := by
  classical
  intro x hx
  by_contra hxs
  obtain ⟨y, hy, ha⟩ := hs.2.2 x (htD hx) hxs
  exact htI hx (hst hy) ha.ne ha

theorem MaximalIn.of_isMaximal {G : SimpleGraph V} {D s : Finset V}
    (hs : s ⊆ D) (hi : Independent G s)
    (hm : ∀ t : Finset V, t ⊆ D → Independent G t → s ⊆ t → t ⊆ s) :
    MaximalIn G D s := by
  classical
  refine ⟨hs, hi, fun x hx hxs => ?_⟩
  by_contra hn
  have hh : Independent G (insert x s) :=
    independent_insert_iff.mpr ⟨hi, fun y hy ha => hn ⟨y,hy,ha⟩⟩
  exact hxs (hm _ (Finset.insert_subset_iff.mpr ⟨hx,hs⟩)
    hh (Finset.subset_insert _ _) (Finset.mem_insert_self _ _))

theorem maximalIn_univ_iff [Fintype V] {G : SimpleGraph V} {s : Finset V} :
    MaximalIn G Finset.univ s ↔ MaximalIndependent G s := by
  refine ⟨fun h => ⟨h.2.1, fun t ht hst => h.isMaximal (Finset.subset_univ t) ht hst⟩,
    fun ⟨hi,hm⟩ => MaximalIn.of_isMaximal (Finset.subset_univ s) hi
      (fun t _ => hm t)⟩

/-- Deleting a vertex cannot decrease the minimum maximal size by more
than one: any maximal set after deletion extends using at most that vertex. -/
theorem extend_maximalIn_erase {G : SimpleGraph V} {D s : Finset V} {x : V}
    (hs : MaximalIn G (D.erase x) s) :
    ∃ t, MaximalIn G D t ∧ s ⊆ t ∧ t.card ≤ s.card + 1 := by
  classical
  have hsD : s ⊆ D := hs.1.trans (Finset.erase_subset _ _)
  have hnot : x ∉ s := fun h => (Finset.mem_erase.mp (hs.1 h)).1 rfl
  by_cases hx : x ∈ D ∧ ∀ y ∈ s, ¬ G.Adj x y
  · refine ⟨insert x s, ⟨Finset.insert_subset_iff.mpr ⟨hx.1, hsD⟩,
      independent_insert_iff.mpr ⟨hs.2.1,hx.2⟩, ?_⟩,
      Finset.subset_insert _ _, by rw [Finset.card_insert_of_notMem hnot]⟩
    intro w hw hn
    obtain ⟨y, hy, ha⟩ := hs.2.2 w
      (Finset.mem_erase.mpr ⟨fun e => hn (e ▸ Finset.mem_insert_self _ _),hw⟩)
      (fun h => hn (Finset.mem_insert_of_mem h))
    exact ⟨y, Finset.mem_insert_of_mem hy, ha⟩
  · refine ⟨s, ⟨hsD, hs.2.1, ?_⟩, fun _ h => h, by omega⟩
    intro w hw hn
    by_cases he : w = x
    · subst w
      by_contra hb
      exact hx ⟨hw, fun y hy ha => hb ⟨y,hy,ha⟩⟩
    · exact hs.2.2 w (Finset.mem_erase.mpr ⟨he,hw⟩) hn

/-- Induced deletion of the closed neighborhood of x. -/
noncomputable def outsideClosed (G : SimpleGraph V) (D : Finset V) (x : V) : Finset V := by
  classical
  exact D.filter fun y => y ≠ x ∧ ¬ G.Adj x y

@[simp] theorem mem_outsideClosed {G : SimpleGraph V} {D : Finset V} {x y : V} :
    y ∈ outsideClosed G D x ↔ y ∈ D ∧ y ≠ x ∧ ¬ G.Adj x y := by
  classical
  simp [outsideClosed]

/-- A maximal set in the closed-neighborhood deletion becomes maximal
on adjoining the distinguished vertex. -/
theorem extend_maximalIn_outsideClosed {G : SimpleGraph V} {D s : Finset V} {x : V}
    (hx : x ∈ D) (hs : MaximalIn G (outsideClosed G D x) s) :
    MaximalIn G D (insert x s) ∧ (insert x s).card = s.card + 1 := by
  classical
  have hnot : x ∉ s := fun h => (mem_outsideClosed.mp (hs.1 h)).2.1 rfl
  refine ⟨⟨Finset.insert_subset_iff.mpr ⟨hx, fun u hu => (mem_outsideClosed.mp (hs.1 hu)).1⟩,
    independent_insert_iff.mpr ⟨hs.2.1, fun u hu => (mem_outsideClosed.mp (hs.1 hu)).2.2⟩,
    ?_⟩, Finset.card_insert_of_notMem hnot⟩
  intro w hw hsw
  by_cases ha : G.Adj x w
  · exact ⟨x, Finset.mem_insert_self _ _, ha.symm⟩
  · have hnx : w ≠ x := fun e => hsw (e ▸ Finset.mem_insert_self _ _)
    obtain ⟨u, hu, he⟩ := hs.2.2 w (mem_outsideClosed.mpr ⟨hw,hnx,ha⟩)
      (fun hm => hsw (Finset.mem_insert_of_mem hm))
    exact ⟨u, Finset.mem_insert_of_mem hu, he⟩

#print axioms extend_maximalIn_erase
#print axioms extend_maximalIn_outsideClosed

end HTTrees
