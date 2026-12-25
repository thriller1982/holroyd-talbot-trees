module

public import HTTrees.ForestNormalized
public import Mathlib.RingTheory.PowerSeries.Basic

@[expose] public section

namespace HTTrees

variable {V : Type*} [DecidableEq V]

/-- Erasing a vertex that has a leaf does not decrease the minimum rank:
the leaf becomes mandatory, and dominates the erased vertex. -/
theorem MinRankOn.erase_support {G : SimpleGraph V} {D : Finset V} {m : ℕ}
    (hm : MinRankOn G D m) {u v : V} (hu : u ∈ D) (ha : G.Adj u v)
    (huniq : ∀ w ∈ D, G.Adj u w → w = v) :
    MinRankOn G (D.erase v) m := by
  intro s hs
  have huv : u ∈ D.erase v := Finset.mem_erase.mpr ⟨ha.ne,hu⟩
  have hus : u ∈ s := by
    by_contra hn
    obtain ⟨w,hw,huw⟩ := hs.2.2 u huv hn
    have H := Finset.mem_erase.mp (hs.1 hw)
    exact H.1 (huniq w H.2 huw)
  apply hm s
  refine ⟨hs.1.trans (Finset.erase_subset _ _),hs.2.1,?_⟩
  intro y hy hyn
  by_cases e : y = v
  · exact ⟨u,hus,e.symm ▸ ha.symm⟩
  · exact hs.2.2 y (Finset.mem_erase.mpr ⟨e,hy⟩) hyn

/-- Domain-specific pendant path u--v--x: u is a leaf and v has exactly
these two neighbors inside D. -/
structure LeafArm (G : SimpleGraph V) (D : Finset V) (u v x : V) : Prop where
  mem_leaf : u ∈ D
  mem_centre : v ∈ D
  mem_parent : x ∈ D
  leaf_adj : G.Adj u v
  centre_adj : G.Adj v x
  parent_ne_leaf : x ≠ u
  leaf_only : ∀ w ∈ D, G.Adj u w → w = v
  centre_only : ∀ w ∈ D, G.Adj v w → w = u ∨ w = x

theorem LeafArm.outsideClosed_eq {G : SimpleGraph V} {D : Finset V} {u v x : V}
    (h : LeafArm G D u v x) :
    outsideClosed G D v = ((D.erase v).erase u).erase x := by
  ext y
  simp only [mem_outsideClosed,Finset.mem_erase]
  constructor
  · intro ⟨hy,hv,hno⟩
    exact ⟨fun e => hno (e.symm ▸ h.centre_adj),fun e => hno (e.symm ▸ h.leaf_adj.symm),hv,hy⟩
  · intro ⟨hx,hu,hv,hy⟩
    exact ⟨hy,hv,fun ha => (h.centre_only y hy ha).elim hu hx⟩

namespace ForestAnalytic
open PowerSeries

theorem IsAdmissible.erase_support {G : SimpleGraph V} {D : Finset V} {m : ℤ}
    (hm : IsAdmissible G D m) {u v : V} (hu : u ∈ D) (ha : G.Adj u v)
    (huniq : ∀ w ∈ D, G.Adj u w → w = v) :
    IsAdmissible G (D.erase v) m := MinRankOn.erase_support hm hu ha huniq

theorem IsAdmissible.erase_leaf_neighbor {G : SimpleGraph V} {D : Finset V} {m : ℤ}
    (hm : IsAdmissible G D m) {u v : V} (hu : u ∈ D) (ha : G.Adj u v)
    (huniq : ∀ w ∈ D, G.Adj u w → w = v) :
    IsAdmissible G ((D.erase v).erase u) (m-1) := (hm.erase_support hu ha huniq).erase u

/-- Actual normalized decomposition for a pendant path at any integer
normalization, including 0 or a negative parameter. -/
theorem forestH_leaf_arm {G : SimpleGraph V} {D : Finset V} {u v x : V}
    (h : LeafArm G D u v x) (m : ℤ) :
    let J := (D.erase v).erase u
    forestH G D m = forestH G J (m-1) + X*forestH G (J.erase x) (m-1) := by
  rw [forestH_leaf_neighbor G D h.mem_leaf h.mem_centre h.leaf_adj h.leaf_only,
    h.outsideClosed_eq]

theorem LeafArm.parent_mem_J {G : SimpleGraph V} {D : Finset V} {u v x : V}
    (h : LeafArm G D u v x) : x ∈ (D.erase v).erase u :=
  Finset.mem_erase.mpr ⟨h.parent_ne_leaf,Finset.mem_erase.mpr ⟨h.centre_adj.ne.symm,h.mem_parent⟩⟩

theorem leafArm_series_decompositions {G : SimpleGraph V} {D : Finset V} {u v x : V}
    (h : LeafArm G D u v x) (m : ℤ) :
    let J := (D.erase v).erase u
    let P := forestH G J (m-1)
    let Q := forestH G (J.erase x) (m-1)
    let R := forestH G (outsideClosed G J x) ((m-1)-1)
    forestH G D m = P+X*Q ∧ P = Q+X*R :=
  ⟨forestH_leaf_arm h m, forestH_delete G _ (LeafArm.parent_mem_J h) (m-1)⟩

#print axioms MinRankOn.erase_support
#print axioms leafArm_series_decompositions

end ForestAnalytic
end HTTrees
