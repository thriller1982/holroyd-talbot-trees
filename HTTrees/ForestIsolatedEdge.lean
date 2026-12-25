module

public import HTTrees.ForestNormalizedDeletion

@[expose] public section

namespace HTTrees

variable {V : Type*} [DecidableEq V]

/-- Adding a new vertex adjacent only to a formerly isolated vertex
does not lower the minimum size of a maximal independent set. -/
theorem MinRankOn.insert_on_isolate {G : SimpleGraph V} {D : Finset V} {u v : V}
    (hu : u ∈ D) (hv : v ∉ D) (ha : G.Adj u v)
    (hui : ∀ y ∈ D, ¬ G.Adj u y) (hvi : ∀ y ∈ D, G.Adj v y → y = u)
    {m : ℕ} (hm : MinRankOn G D m) : MinRankOn G (insert v D) m := by
  intro s hs
  by_cases hvS : v ∈ s
  · have huS : u ∉ s := fun huS => hs.2.1 huS hvS ha.ne ha
    let r := s.erase v
    have hr : r ⊆ D := fun y hy =>
      (Finset.mem_insert.mp (hs.1 (Finset.mem_of_mem_erase hy))).resolve_left (Finset.mem_erase.mp hy).1
    have hri : Independent G r := hs.2.1.mono (Finset.erase_subset _ _)
    have ht : MaximalIn G D (insert u r) := by
      refine ⟨Finset.insert_subset_iff.mpr ⟨hu,hr⟩,
        independent_insert_iff.mpr ⟨hri,fun y hy => hui y (hr hy)⟩,?_⟩
      intro y hy hyn
      have hyu : y ≠ u := fun e => hyn (e.symm ▸ Finset.mem_insert_self _ _)
      have hyS : y ∉ s := fun hys => hyn (Finset.mem_insert_of_mem
        (Finset.mem_erase.mpr ⟨fun e => hv (e ▸ hy),hys⟩))
      obtain ⟨z,hzs,hyz⟩ := hs.2.2 y (Finset.mem_insert_of_mem hy) hyS
      have hzv : z ≠ v := fun e => hyu (hvi y hy ((e ▸ hyz).symm))
      exact ⟨z,Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hzv,hzs⟩),hyz⟩
    have hcard : (insert u r).card = s.card := by
      rw [Finset.card_insert_of_notMem (fun hu' => huS (Finset.mem_of_mem_erase hu'))]
      exact Finset.card_erase_add_one hvS
    exact hcard ▸ hm _ ht
  · have H : MaximalIn G D s := by
      refine ⟨fun y hy => (Finset.mem_insert.mp (hs.1 hy)).resolve_left (fun e => hvS (e ▸ hy)),
        hs.2.1,fun y hy hyn => hs.2.2 y (Finset.mem_insert_of_mem hy) hyn⟩
    exact hm _ H

namespace ForestAnalytic

open PowerSeries
open scoped PowerSeries

theorem IsAdmissible.insert_on_isolate {G : SimpleGraph V} {D : Finset V} {u v : V}
    (hu : u ∈ D) (hv : v ∉ D) (ha : G.Adj u v)
    (hui : ∀ y ∈ D, ¬ G.Adj u y) (hvi : ∀ y ∈ D, G.Adj v y → y = u)
    {m : ℤ} (hm : IsAdmissible G D m) : IsAdmissible G (insert v D) m :=
  MinRankOn.insert_on_isolate hu hv ha hui hvi hm

theorem forestH_insert_on_isolate {G : SimpleGraph V} {D : Finset V} {u v : V}
    (hu : u ∈ D) (hv : v ∉ D) (ha : G.Adj u v)
    (hui : ∀ y ∈ D, ¬ G.Adj u y) (hvi : ∀ y ∈ D, G.Adj v y → y = u) (m : ℤ) :
    forestH G (insert v D) m = (1+X)*forestH G D m := by
  have H : outsideClosed G (insert v D) v = D.erase u := by
    ext y
    simp only [mem_outsideClosed,Finset.mem_insert,Finset.mem_erase]
    constructor
    · rintro ⟨rfl | hy,hn,hno⟩
      · exact False.elim (hn rfl)
      · exact ⟨fun e => hno (e.symm ▸ ha.symm),hy⟩
    · rintro ⟨hnu,hy⟩
      exact ⟨Or.inr hy,fun e => hv (e ▸ hy),fun had => hnu (hvi y hy had)⟩
  rw [forestH_delete G _ (Finset.mem_insert_self _ _) m,H,Finset.erase_insert hv,
    ← forestH_isolated G D hu hui,add_mul,one_mul]

#print axioms IsAdmissible.insert_on_isolate
#print axioms forestH_insert_on_isolate

end ForestAnalytic
end HTTrees
