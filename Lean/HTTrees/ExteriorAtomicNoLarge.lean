module

public import HTTrees.AtomicAlternatingEndpoint
public import HTTrees.ForestPivotalFamilyBound

@[expose] public section

namespace HTTrees

open PowerSeries ForestAnalytic
open scoped PowerSeries

theorem shifted_intersecting_tail_two {P : Finset (Finset ℕ)} {r : ℕ} (hr : 2  ≤  r)
    (hs : ShiftedFaces P) (hi : Intersecting P) (hR : ∀ A∈P,A.card=r) :
    TwoIntersecting (shiftedTail P 1) := by
  intro A hA B hB
  obtain ⟨hAP,hA₀⟩ := Finset.mem_filter.mp hA
  obtain ⟨hBP,hB₀⟩ := Finset.mem_filter.mp hB
  have ha : 0∉A := fun h => Finset.disjoint_left.mp hA₀ h (by decide)
  have hb : 0∉B := fun h => Finset.disjoint_left.mp hB₀ h (by decide)
  by_cases he : A=B
  · rw [he,Finset.inter_self,hR B hBP]
    exact hr
  obtain ⟨x,hxA,hxB⟩ := hi A hAP B hBP he
  have hx : 0<x := Nat.pos_of_ne_zero (fun h => ha (h ▸ hxA))
  have hs' := hs A hAP hx hxA ha
  have hne : insert 0 (A.erase x) ≠ B := fun h => hb (h ▸ Finset.mem_insert_self _ _)
  obtain ⟨y,hyA,hyB⟩ := hi _ hs' B hBP hne
  have hy : y∈A.erase x := (Finset.mem_insert.mp hyA).resolve_left (fun h => hb (h ▸ hyB))
  have H : ({x,y} : Finset ℕ)⊆A∩B := by
    refine Finset.insert_subset_iff.mpr ⟨Finset.mem_inter.mpr ⟨hxA,hxB⟩,
      Finset.singleton_subset_iff.mpr (Finset.mem_inter.mpr ⟨(Finset.mem_erase.mp hy).2,hyB⟩)⟩
  have hc := Finset.card_le_card H
  rwa [Finset.card_insert_of_notMem (by simpa using (Finset.mem_erase.mp hy).1.symm),
    Finset.card_singleton] at hc

theorem shifted_intersecting_headDeletion_two {P : Finset (Finset ℕ)} {r : ℕ} (hr : 2  ≤  r)
    (hs : ShiftedFaces P) (hi : Intersecting P) (hR : ∀ A∈P,A.card=r) :
    TwoIntersecting (headDeletion P) := by
  intro A hA B hB
  obtain ⟨X,hX,rfl⟩ := Finset.mem_image.mp hA
  obtain ⟨Y,hY,rfl⟩ := Finset.mem_image.mp hB
  have hx : 0∉X := fun h => Finset.disjoint_left.mp (Finset.mem_filter.mp hX).2 h (by decide)
  have hy : 0∉Y := fun h => Finset.disjoint_left.mp (Finset.mem_filter.mp hY).2 h (by decide)
  have he : headLift (headDrop X∩headDrop Y)=X∩Y := by
    rw [headLift,Finset.map_inter]
    change headLift (headDrop X) ∩ headLift (headDrop Y)=X∩Y
    rw [headLift_drop hx,headLift_drop hy]
  have hc : (headDrop X∩headDrop Y).card=(X∩Y).card := by
    rw [← he,headLift,Finset.card_map]
  rw [hc]
  exact shifted_intersecting_tail_two hr hs hi hR X hX Y hY

private theorem finite_headDeletion_card (A : Finset (Finset ℕ)) :
    (headDeletion A).card=(shiftedTail A 1).card := by
  apply Finset.card_image_iff.mpr
  intro X hx Y hy h
  have hx₀ : 0∉X := fun h => Finset.disjoint_left.mp (Finset.mem_filter.mp hx).2 h (by decide)
  have hy₀ : 0∉Y := fun h => Finset.disjoint_left.mp (Finset.mem_filter.mp hy).2 h (by decide)
  have H := congrArg headLift h
  rwa [headLift_drop hx₀,headLift_drop hy₀] at H

/-- The non-large family bound once simultaneous shifts identify the
head section with the rank of the full contraction. -/
theorem forest_no_large_from_shifted {V : Type*} [LinearOrder V]
    {G : SimpleGraph V} (hG : G.IsAcyclic) (D : Finset V) {r : ℕ} (hr : 3 ≤ r)
    (hm : IsAdmissible G D (2*r)) (hD : 4*r  ≤  D.card)
    {P A : Finset (Finset ℕ)} (hdP : DownwardFaces P) (hsP : ShiftedFaces P) (heP : FacesExtendTo P (2*r))
    (hface : ∀ i,(shiftedRank P i).card=(Exterior.degreeFaces G D i).card)
    (ha : A⊆P) (hsA : ShiftedFaces A) (hi : Intersecting A) (hR : ∀ S∈A,S.card=r) {e : ℚ}
    (hHead : ((A.filter (0∈·)).card : ℚ) ≤ momentL G D r momentT₀+e) :
    (A.card : ℚ) ≤ momentL G D r momentF+e := by
  have HA : headDeletion A⊆headDeletion P := by
    apply Finset.image_mono
    exact Finset.filter_subset_filter _ ha
  have HA₂ := shifted_intersecting_headDeletion_two (by omega : 2  ≤  r) hsA hi hR
  have HRank (S : Finset ℕ) (hS : S∈headDeletion A) : S.card=r := by
    obtain ⟨T,hT,rfl⟩ := Finset.mem_image.mp hS
    have H₀ : 0∉T := fun h => Finset.disjoint_left.mp (Finset.mem_filter.mp hT).2 h (by decide)
    have E := congrArg Finset.card (headLift_drop H₀)
    rw [headLift,Finset.card_map,hR T (Finset.mem_filter.mp hT).1] at E
    exact E
  have HBound := forest_pivotal_family_bound hG D hr hm hD hdP hsP heP hface HA
    (headDeletion_shifted hsA) HA₂ HRank
  rw [finite_headDeletion_card] at HBound
  have HCard := Finset.card_filter_add_card_filter_not (s:=A) (p:=fun T => 0∈T)
  have Htail : shiftedTail A 1=A.filter (fun T => 0∉T) := by
    ext x
    simp [shiftedTail,show Finset.range 1={0} by decide]
  rw [← Htail] at HCard
  have HCard' : ((A.filter (0∈·)).card : ℚ)+((shiftedTail A 1).card : ℚ)=(A.card : ℚ) :=
    by exact_mod_cast HCard
  have E : pivotalUpper=momentT₀ := by unfold pivotalUpper pivotalGeom momentT₀ momentR₀; ring
  rw [E] at HBound
  rw [momentF_eq_tails,map_add]
  linarith only [HBound,hHead,HCard']

#print axioms shifted_intersecting_headDeletion_two
#print axioms forest_no_large_from_shifted

end HTTrees
