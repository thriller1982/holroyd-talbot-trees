module

public import HTTrees.LeafArmReduction

@[expose] public section

namespace HTTrees

variable {V R : Type*} [DecidableEq V] [CommSemiring R]

/-- Splitting at adjacent centers yields an absent part and two
closed-neighborhood terms, with no case selecting both centers. -/
theorem independenceSeries_adjacent_split (G : SimpleGraph V) (D : Finset V)
    {v x : V} (hv : v ∈ D) (hx : x ∈ D) (ha : G.Adj v x) (z : R) :
    independenceSeries G D z =
      independenceSeries G ((D.erase v).erase x) z +
        z * independenceSeries G (outsideClosed G D v) z +
        z * independenceSeries G (outsideClosed G D x) z := by
  have hex : x ∈ D.erase v := Finset.mem_erase.mpr ⟨ha.ne.symm,hx⟩
  have H : outsideClosed G (D.erase v) x = outsideClosed G D x := by
    ext y
    simp only [mem_outsideClosed,Finset.mem_erase]
    constructor
    · rintro ⟨⟨_,hy⟩,h₁,h₂⟩
      exact ⟨hy,h₁,h₂⟩
    · rintro ⟨hy,h₁,h₂⟩
      exact ⟨⟨fun e => h₂ (e.symm ▸ ha.symm),hy⟩,h₁,h₂⟩
  rw [independenceSeries_delete G D hv,independenceSeries_delete G _ hex,H]
  ac_rfl

/-- Two specified leaves on adjacent, distinct supports. -/
structure AdjacentLeafPair (G : SimpleGraph V) (D : Finset V) (u v w x : V) : Prop where
  mem_u : u ∈ D
  mem_v : v ∈ D
  mem_w : w ∈ D
  mem_x : x ∈ D
  leaf_v : G.Adj u v
  leaf_x : G.Adj w x
  edge : G.Adj v x
  u_ne_w : u ≠ w
  u_ne_x : u ≠ x
  w_ne_v : w ≠ v
  only_v : ∀ t ∈ D, G.Adj u t → t = v
  only_x : ∀ t ∈ D, G.Adj w t → t = x

theorem AdjacentLeafPair.symm {G : SimpleGraph V} {D : Finset V} {u v w x : V}
    (h : AdjacentLeafPair G D u v w x) : AdjacentLeafPair G D w x u v :=
  ⟨h.mem_w,h.mem_x,h.mem_u,h.mem_v,h.leaf_x,h.leaf_v,h.edge.symm,
    h.u_ne_w.symm,h.w_ne_v,h.u_ne_x,h.only_x,h.only_v⟩

theorem AdjacentLeafPair.closed_part (G : SimpleGraph V) (D : Finset V) {u v w x : V}
    (h : AdjacentLeafPair G D u v w x) (z : R) :
    independenceSeries G (outsideClosed G D v) z =
      (1+z)*independenceSeries G (outsideClosed G ((D.erase u).erase w) v) z := by
  have hw : w ∈ outsideClosed G D v := mem_outsideClosed.mpr
    ⟨h.mem_w,h.w_ne_v,fun ha => h.edge.ne (h.only_x v h.mem_v ha.symm)⟩
  have hi (y : V) (hy : y ∈ outsideClosed G D v) : ¬ G.Adj w y := by
    intro hyw
    have H := mem_outsideClosed.mp hy
    exact H.2.2 ((h.only_x y H.1 hyw).symm ▸ h.edge)
  have he : (outsideClosed G D v).erase w = outsideClosed G ((D.erase u).erase w) v := by
    ext y
    simp only [mem_outsideClosed,Finset.mem_erase]
    constructor
    · rintro ⟨hw,hy,hv,hno⟩
      exact ⟨⟨hw,fun e => hno (e.symm ▸ h.leaf_v.symm),hy⟩,hv,hno⟩
    · rintro ⟨⟨hw,_,hy⟩,hv,hno⟩
      exact ⟨hw,hy,hv,hno⟩
  rw [independenceSeries_isolated G _ hw hi,he]

/-- Algebra-free independence-series identity behind §2's double-leaf
reduction. It does not need the extra leaves used in the rank bound. -/
theorem AdjacentLeafPair.series (G : SimpleGraph V) (D : Finset V) {u v w x : V}
    (h : AdjacentLeafPair G D u v w x) (z : R) :
    let D' := (D.erase u).erase w
    let D'' := (D'.erase v).erase x
    independenceSeries G D z =
      (1+z)*independenceSeries G D' z + z*(1+z)*independenceSeries G D'' z := by
  let D' := (D.erase u).erase w
  let core := (D.erase v).erase x
  have hvc : v ∈ D' := by
    exact Finset.mem_erase.mpr ⟨h.w_ne_v.symm,Finset.mem_erase.mpr ⟨h.leaf_v.ne.symm,h.mem_v⟩⟩
  have hxc : x ∈ D' := by
    exact Finset.mem_erase.mpr ⟨h.leaf_x.ne.symm,Finset.mem_erase.mpr ⟨h.u_ne_x.symm,h.mem_x⟩⟩
  have hu : u ∈ core := Finset.mem_erase.mpr ⟨h.u_ne_x,Finset.mem_erase.mpr ⟨h.leaf_v.ne,h.mem_u⟩⟩
  have hw : w ∈ core.erase u := Finset.mem_erase.mpr
    ⟨h.u_ne_w.symm,Finset.mem_erase.mpr ⟨h.leaf_x.ne,Finset.mem_erase.mpr ⟨h.w_ne_v,h.mem_w⟩⟩⟩
  have hi (y : V) (hy : y ∈ core) : ¬ G.Adj u y := by
    intro ha
    obtain ⟨_,hv,hy⟩ := Finset.mem_erase.mp hy |>.imp_right Finset.mem_erase.mp
    exact hv (h.only_v _ hy ha)
  have hj (y : V) (hy : y ∈ core.erase u) : ¬ G.Adj w y := by
    intro ha
    obtain ⟨hx,hy'⟩ := Finset.mem_erase.mp (Finset.mem_of_mem_erase hy)
    exact hx (h.only_x _ (Finset.mem_of_mem_erase hy') ha)
  have he : (core.erase u).erase w = (D'.erase v).erase x := by
    ext y
    simp only [core,D',Finset.mem_erase]
    tauto
  have HW : independenceSeries G core z =
      (1+z)*((1+z)*independenceSeries G ((D'.erase v).erase x) z) := by
    rw [independenceSeries_isolated G _ hu hi,independenceSeries_isolated G _ hw hj,he]
  have hxPart := AdjacentLeafPair.closed_part G D h.symm z
  have hc : ((D.erase w).erase u) = D' := by ext y; simp only [D',Finset.mem_erase]; tauto
  rw [hc] at hxPart
  change _ = (1+z)*independenceSeries G D' z + _
  rw [independenceSeries_adjacent_split G D h.mem_v h.mem_x h.edge,
    independenceSeries_adjacent_split G D' hvc hxc h.edge, AdjacentLeafPair.closed_part G D h z, hxPart, HW]
  ring

namespace ForestAnalytic

theorem forestH_adjacent_leaf_pair {G : SimpleGraph V} {D : Finset V}
    {u v w x : V} (h : AdjacentLeafPair G D u v w x) (m : ℤ) :
    let D' := (D.erase u).erase w
    let D'' := (D'.erase v).erase x
    forestH G D m = forestH G D' (m-1) + ratio * forestH G D'' (m-1) := by
  simp only [forestH]
  rw [AdjacentLeafPair.series G D h ratio,mul_add,← mul_assoc,scaleAt_mul_one_add_ratio]
  rw [show scaleAt m * (ratio * (1+ratio) *
      independenceSeries G ((((D.erase u).erase w).erase v).erase x) ratio) =
      ratio * ((scaleAt m * (1+ratio)) *
      independenceSeries G ((((D.erase u).erase w).erase v).erase x) ratio) by ac_rfl,
    scaleAt_mul_one_add_ratio]

#print axioms forestH_adjacent_leaf_pair
end ForestAnalytic
end HTTrees
