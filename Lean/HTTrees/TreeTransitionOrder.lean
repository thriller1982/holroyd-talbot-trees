module

public import HTTrees.TreePostorderBoundary
public import HTTrees.ExteriorTransitionFirstLarge
public import Mathlib.Data.List.Sort

@[expose] public section

namespace HTTrees

variable {V : Type} [LinearOrder V] [Fintype V]

def supportOrderRel (G : SimpleGraph V) (root : V) (L : Finset V) (x y : V) : Prop :=
  (y∈L → x∈L) ∧ (x∉L → G.dist root y ≤ G.dist root x)

theorem supportOrderRel_trans (G : SimpleGraph V) (root : V) (L : Finset V) :
    ∀ {x y z}, supportOrderRel G root L x y → supportOrderRel G root L y z → supportOrderRel G root L x z := by
  intro x y z h h'
  refine ⟨h.1 ∘ h'.1,fun hx => ?_⟩
  exact (h'.2 (fun hy => hx (h.1 hy))).trans (h.2 hx)

theorem supportOrderRel_total (G : SimpleGraph V) (root : V) (L : Finset V) :
    ∀ x y, supportOrderRel G root L x y ∨ supportOrderRel G root L y x := by
  intro x y
  by_cases hx : x∈L
  · exact Or.inl ⟨fun _ => hx,fun h => False.elim (h hx)⟩
  · by_cases hy : y∈L
    · exact Or.inr ⟨fun _ => hy,fun h => False.elim (h hy)⟩
    · rcases le_total (G.dist root x) (G.dist root y) with hd|hd
      · exact Or.inr ⟨fun h => False.elim (hx h),fun _ => hd⟩
      · exact Or.inl ⟨fun h => False.elim (hy h),fun _ => hd⟩

noncomputable def supportOrderList (G : SimpleGraph V) (root : V) (L : Finset V) : List V := by
  classical
  exact (Finset.univ.toList : List V).mergeSort (fun x y => decide (supportOrderRel G root L x y))

theorem supportOrderList_properties (G : SimpleGraph V) (root : V) (L : Finset V) :
    let l := supportOrderList G root L
    l.Nodup ∧ l.toFinset=Finset.univ ∧ l.Pairwise (supportOrderRel G root L) := by
  classical
  let f := fun x y => decide (supportOrderRel G root L x y)
  have Hp := List.mergeSort_perm (Finset.univ.toList : List V) f
  have Ht : ∀ a b c, f a b → f b c → f a c := by
    intro a b c h h'
    exact decide_eq_true (supportOrderRel_trans G root L (of_decide_eq_true h) (of_decide_eq_true h'))
  have Htot : ∀ a b, (f a b || f b a)=true := by
    intro a b
    simpa [f] using supportOrderRel_total G root L a b
  have H := List.pairwise_mergeSort Ht Htot (Finset.univ.toList : List V)
  change (Finset.univ.toList.mergeSort f : List V).Nodup ∧ _ ∧ _
  refine ⟨Hp.nodup_iff.mpr (Finset.nodup_toList _),?_,?_⟩
  · ext x
    simp [supportOrderList]
  · simpa [supportOrderList,f] using H

theorem supportOrderList_prefix (G : SimpleGraph V) (root : V) (L : Finset V) (i : ℕ)
    (hi : i < (supportOrderList G root L).length) :
    let l := supportOrderList G root L
    let C := (l.take i).toFinset
    let v := l[i]
    (∀ x∈C,x∉L → ∀ y, G.dist root x < G.dist root y → y∈C) ∧
    ((insert v C)⊆L ∨ (L⊆C ∧ v∉L)) := by
  classical
  let l := supportOrderList G root L
  let C := (l.take i).toFinset
  let v := l[i]
  obtain ⟨hl,hu,hs⟩ := supportOrderList_properties G root L
  have H (x : V) (hx : x∈C) (y : V) (hy : y∉C) : supportOrderRel G root L x y := by
    have H' : y∈l := List.mem_toFinset.mp (hu.symm ▸ Finset.mem_univ y)
    obtain ⟨a,ha,ha'⟩ := List.mem_take_iff_getElem.mp (List.mem_toFinset.mp hx)
    obtain ⟨b,hb,hb'⟩ := List.mem_iff_getElem.mp H'
    have hbi : i ≤ b := by
      by_contra hn
      exact hy (List.mem_toFinset.mpr (List.mem_take_iff_getElem.mpr ⟨b,by omega,hb'⟩))
    rw [← ha',← hb']
    exact List.pairwise_iff_getElem.mp hs a b (by omega) hb (by omega)
  have hv : v∉C := by
    intro hv
    obtain ⟨j,hj,hj'⟩ := List.mem_take_iff_getElem.mp (List.mem_toFinset.mp hv)
    have E := (List.nodup_iff_injective_get.mp hl) (show l.get ⟨j,by omega⟩=l.get ⟨i,hi⟩ from hj')
    have EE := congrArg Fin.val E
    change j=i at EE
    omega
  change _ ∧ (insert v C⊆L ∨ (L⊆C ∧ v∉L))
  constructor
  · intro x hx hxL y hy
    by_contra hn
    exact (not_le_of_gt hy) ((H x hx y hn).2 hxL)
  · by_cases h : v∈L
    · exact Or.inl (Finset.insert_subset_iff.mpr ⟨h,fun x hx => (H x hx v hv).1 h⟩)
    · refine Or.inr ⟨?_,h⟩
      intro y hyL
      by_contra hy
      have hy' : y∈l := List.mem_toFinset.mp (hu.symm ▸ Finset.mem_univ y)
      obtain ⟨j,hj,hj'⟩ := List.mem_iff_getElem.mp hy'
      have hji : i ≤ j := by
        by_contra hn
        exact hy (List.mem_toFinset.mpr (List.mem_take_iff_getElem.mpr ⟨j,by omega,hj'⟩))
      rcases eq_or_lt_of_le hji with E|E
      · subst j
        apply h
        change l[i]∈L
        rwa [hj']
      · exact h ((List.pairwise_iff_getElem.mp hs i j hi hj E).1 (hj' ▸ hyL))

#print axioms supportOrderList_prefix

end HTTrees
