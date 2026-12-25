module

public import HTTrees.IntervalMarker

@[expose] public section

namespace HTTrees

def DownwardFaces (P : Finset (Finset ℕ)) : Prop :=
  ∀ s ∈ P, ∀ {t : Finset ℕ}, t ⊆ s → t ∈ P

def ShiftedFaces (P : Finset (Finset ℕ)) : Prop :=
  ∀ s ∈ P, ∀ {x y : ℕ}, x < y → y ∈ s → x ∉ s → insert x (s.erase y) ∈ P

def FacesExtendTo (P : Finset (Finset ℕ)) (m : ℕ) : Prop :=
  ∀ s ∈ P, s.card < m → ∃ x ∉ s, insert x s ∈ P

private theorem add_least_missing {P : Finset (Finset ℕ)} {m i : ℕ} {s : Finset ℕ}
    (hshift : ShiftedFaces P) (hExt : FacesExtendTo P m)
    (hs : s ∈ P) (hc : s.card < m) (hp : Finset.range i ⊆ s) (hi : i ∉ s) :
    insert i s ∈ P := by
  obtain ⟨x,hx,hxs⟩ := hExt s hs hc
  by_cases e : x = i
  · simpa only [e] using hxs
  · have hix : i < x := by
      by_contra hn
      have hh : x < i := by omega
      exact hx (hp (Finset.mem_range.mpr hh))
    have hn : i ∉ insert x s := by simp [Ne.symm e,hi]
    have H := hshift _ hxs hix (Finset.mem_insert_self _ _) hn
    rw [Finset.erase_insert hx] at H
    exact H

/-- A marker with k available prefix slots can fill them one at a time
by shifting an arbitrary extension to the least missing position. -/
theorem marker_fill_prefix {P : Finset (Finset ℕ)} {B : Finset ℕ} {m k : ℕ}
    (hshift : ShiftedFaces P) (hExt : FacesExtendTo P m)
    (hB : B ∈ P) (hkB : k + B.card = m) (hd : Disjoint B (Finset.range k)) :
    ∀ i ≤ k, B ∪ Finset.range i ∈ P := by
  intro i hi
  induction i with
  | zero => simpa
  | succ i ih =>
    have hik : i < k := by omega
    let s := B ∪ Finset.range i
    have hs : s ∈ P := ih hik.le
    have hh : Disjoint B (Finset.range i) := hd.mono_right (Finset.range_subset_range.mpr hik.le)
    have hc : s.card < m := by
      change (B ∪ Finset.range i).card < m
      rw [Finset.card_union_of_disjoint hh,Finset.card_range]
      omega
    have hni : i ∉ s := by
      have hnot : i ∉ B := fun h => Finset.disjoint_left.mp hd h (Finset.mem_range.mpr hik)
      simp [s,hnot]
    have H := add_least_missing hshift hExt hs hc Finset.subset_union_right hni
    simpa only [s,Finset.range_add_one,Finset.union_insert] using H

/-- Every subset of the available prefix lies in the same interval. -/
theorem marker_all_subsets {P : Finset (Finset ℕ)} {B A : Finset ℕ} {m k : ℕ}
    (hdown : DownwardFaces P) (hshift : ShiftedFaces P) (hExt : FacesExtendTo P m)
    (hB : B ∈ P) (hkB : k + B.card = m) (hd : Disjoint B (Finset.range k))
    (hA : A ⊆ Finset.range k) : B ∪ A ∈ P :=
  hdown _ (marker_fill_prefix hshift hExt hB hkB hd k le_rfl)
    (Finset.union_subset_union (by rfl) hA)

#print axioms marker_all_subsets

end HTTrees
