module

public import HTTrees.ForestLinkIsolate
public import HTTrees.ForestTransitionAffine

@[expose] public section

namespace HTTrees

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}

noncomputable def leavesAt (G : SimpleGraph V) (D : Finset V) (u : V) : Finset V := by
  classical
  exact D.filter (fun w => G.Adj w u ∧ ∀ z ∈ D, G.Adj w z → z=u)

theorem mem_leavesAt {D : Finset V} {u w : V} :
    w∈leavesAt G D u ↔ w∈D ∧ G.Adj w u ∧ ∀ z ∈ D, G.Adj w z → z=u := by
  classical
  exact Finset.mem_filter

theorem outsideClosed_of_leaf {D : Finset V} {u w : V} (hw : w∈leavesAt G D u) :
    outsideClosed G D w = (D.erase u).erase w := by
  obtain ⟨hwD,hwU,hu⟩ := mem_leavesAt.mp hw
  ext x
  simp only [mem_outsideClosed,Finset.mem_erase]
  constructor
  · intro ⟨hD,hx,hna⟩
    exact ⟨hx,fun e => hna (e ▸ hwU),hD⟩
  · rintro ⟨hx,hne,hD⟩
    exact ⟨hD,hx,fun h => hne (hu x hD h)⟩

theorem isolated_link_mem_supportLeaves (hG : G.IsAcyclic) {D : Finset V} {v x : V}
    (hi : x∈isolatedOn G (outsideClosed G D v))
    (hne : ∀ w∈D, ∃ u∈D, G.Adj w u) :
    ∃ u∈D, G.Adj v u ∧ x∈leavesAt G D u := by
  obtain ⟨hJ,hiso⟩ := mem_isolatedOn.mp hi
  obtain ⟨hxD,hxv,hxna⟩ := mem_outsideClosed.mp hJ
  obtain ⟨u,huD,hxu⟩ := hne x hxD
  have huv : u≠v := fun h => hxna (h ▸ hxu.symm)
  have hau : G.Adj v u := by
    by_contra hn
    exact hiso u (mem_outsideClosed.mpr ⟨huD,huv,hn⟩) hxu
  exact ⟨u,huD,hau,mem_leavesAt.mpr ⟨hxD,hxu,
    fun z hz hxz => forest_link_isolated_neighbor_unique hG hi hz huD hxz hxu⟩⟩

theorem isolated_link_card_le_of_unique_support (hG : G.IsAcyclic) {D : Finset V} {v : V}
    (hne : ∀ w∈D, ∃ u∈D, G.Adj w u)
    (huniq : ∀ u∈D, ∀ w∈D, G.Adj v u → G.Adj v w →
      (leavesAt G D u).Nonempty → (leavesAt G D w).Nonempty → u=w)
    (hcard : ∀ u∈D, (leavesAt G D u).card≤3) :
    (isolatedOn G (outsideClosed G D v)).card≤3 := by
  by_cases h : (isolatedOn G (outsideClosed G D v)).Nonempty
  · obtain ⟨x,hx⟩ := h
    obtain ⟨u,huD,huV,huL⟩ := isolated_link_mem_supportLeaves hG hx hne
    refine (Finset.card_le_card ?_).trans (hcard u huD)
    intro y hy
    obtain ⟨w,hwD,hwV,hwL⟩ := isolated_link_mem_supportLeaves hG hy hne
    exact (huniq u huD w hwD huV hwV ⟨x,huL⟩ ⟨y,hwL⟩).symm ▸ hwL
  · rw [Finset.not_nonempty_iff_eq_empty.mp h,Finset.card_empty]
    omega

end HTTrees

namespace HTTrees.ForestAnalytic

open PowerSeries
open scoped PowerSeries

variable {V : Type*} [DecidableEq V]

/-- At a leaf the star is the normalization minus the first moment
of its support's link. -/
theorem forest_leaf_star_eq {G : SimpleGraph V} {D : Finset V} {w u : V}
    (hw : w∈leavesAt G D u) (hu : u∈D) (r : ℕ) :
    vertexMomentL G D w r 1=momentL G D r X-vertexMomentL G D u r X := by
  obtain ⟨hwD,hwu,huniq⟩ := mem_leavesAt.mp hw
  have E := independenceSeries_leaf_neighbor G D hwD hu hwu huniq (X : ℚ⟦X⟧)
  rw [← outsideClosed_of_leaf hw] at E
  have H (F : ℚ⟦X⟧) : momentL G D r F=coeff r (independenceSeries G D (X : ℚ⟦X⟧)*momentSubst F) := rfl
  rw [H,vertexMomentL,vertexMomentL,map_one,mul_one,momentSubst_X,E,add_mul,
    show (1+X)*independenceSeries G (outsideClosed G D w) X*toZ =
      ((1+X)*toZ)*independenceSeries G (outsideClosed G D w) X by ring,
    toZ_cancel,map_add]
  ring

/-- The nonnegative slice expansion gives the link first moment at
most half of its total, in unnormalized form. -/
theorem forest_link_first_moment_le_half {G : SimpleGraph V} (hG : G.IsAcyclic)
    {D : Finset V} {u : V} (hu : u∈D) {r : ℕ} (hr : 0<r)
    (hm : IsAdmissible G D (2*r)) :
    2*vertexMomentL G D u r X≤vertexMomentL G D u r 1 := by
  let S := forestH G (outsideClosed G D u) (2*r-1 : ℤ)
  have hS : CoeffNN S := coeffNN_forestH hG (hm.outsideClosed hu)
  have H := phi_mix_affine (k:=r-1) (B:=r) (S:=S) (F:=X) (a:=0) (b:=1/2) hS (by
    intro K hK
    rw [phi_X_eq_binomial_mean K r hr,zero_mul,zero_add]
    apply mul_le_mul_of_nonneg_right _ (by rw [phi_one]; positivity)
    apply (div_le_iff₀ (by positivity)).mpr
    have Hkr : (K : ℚ)≤r := by exact_mod_cast (show K≤r by omega)
    push_cast
    linarith)
  rw [show r-1+r=2*r-1 by omega,zero_mul,zero_add] at H
  have He (F : ℚ⟦X⟧) : vertexMomentL G D u r F=phi (r-1) (2*r-1) (F*S) := by
    rw [vertexMomentL_eq_phi G D u hr,show ((2*r-1 : ℕ) : ℤ)=(2*r-1 : ℤ) by omega]
  rw [He X,He 1,one_mul]
  linarith only [H]

#print axioms forest_leaf_star_eq
#print axioms forest_link_first_moment_le_half
#print axioms isolated_link_card_le_of_unique_support

end HTTrees.ForestAnalytic
