module

public import HTTrees.PivotalSections

@[expose] public section

namespace HTTrees

/-- Keeping no two complementary classes, and a common missing point
in the central class, prevents every possible new pivotal conflict. -/
theorem pivotal_selection_twoIntersecting {P Q : Finset (Finset ℕ)} {v : ℕ}
    (hs : ShiftedFaces P) (hP : TwoIntersecting P)
    (hpiv : ∀ D ∈ Q, IsPivotal P v D)
    (hnc : ∀ D ∈ Q, ∀ E ∈ Q, D.card ≠ E.card → D.card+E.card ≠ v+1)
    (hmid : ∃ x < v, ∀ D ∈ Q, 2*D.card=v+1 → x∉D) :
    TwoIntersecting ((P.filter (v ∉ ·)) ∪ Q) := by
  obtain ⟨x,hx,hmiss⟩ := hmid
  intro D hD E hE
  rcases Finset.mem_union.mp hD with hD' | hD' <;>
    rcases Finset.mem_union.mp hE with hE' | hE'
  · exact hP _ (Finset.mem_filter.mp hD').1 _ (Finset.mem_filter.mp hE').1
  · exact absent_meets_pivotal hP (Finset.mem_filter.mp hD').1 (Finset.mem_filter.mp hD').2 (hpiv E hE')
  · rw [Finset.inter_comm]
    exact absent_meets_pivotal hP (Finset.mem_filter.mp hE').1 (Finset.mem_filter.mp hE').2 (hpiv D hD')
  · by_contra! h
    have H := pivotal_conflict_ranks hs hP (hpiv D hD') (hpiv E hE') h
    have he : D.card=E.card := by
      by_contra hn
      exact hnc D hD' E hE' hn H
    exact (not_lt_of_ge (pivotal_missing_same_meet hs hP (hpiv D hD') (hpiv E hE') hx
      (hmiss D hD' (by omega)) (hmiss E hE' (by omega)))) h

theorem twoIntersecting_upwardClosure {P : Finset (Finset ℕ)} {m : ℕ} (hP : TwoIntersecting P) :
    TwoIntersecting ((Finset.range m).powerset.filter (fun S =>
      (P.filter fun A => A ⊆ S).Nonempty)) := by
  classical
  intro S hS T hT
  obtain ⟨A,hA'⟩ := (Finset.mem_filter.mp hS).2
  obtain ⟨B,hB'⟩ := (Finset.mem_filter.mp hT).2
  obtain ⟨hA,hAS⟩ := Finset.mem_filter.mp hA'
  obtain ⟨hB,hBT⟩ := Finset.mem_filter.mp hB'
  exact (hP _ hA _ hB).trans (Finset.card_le_card (Finset.inter_subset_inter hAS hBT))

/-- If a two-intersecting family contains a pair, every member contains it. -/
theorem twoIntersecting_pair_subset {P : Finset (Finset ℕ)} (hP : TwoIntersecting P)
    {A : Finset ℕ} (hA : A ∈ P) (h₂ : A.card=2) : ∀ B ∈ P, A ⊆ B := by
  intro B hB
  have H := hP _ hA _ hB
  have he : A ∩ B = A := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (h₂.symm ▸ H)
  exact he ▸ Finset.inter_subset_right

/-- The selected central class has at least two fifths of the
class's mass, while sharing a point that it omits. -/
theorem pivotal_middle_keep_fraction {A : Type*} [DecidableEq A] (T : Finset A)
    (F : Finset (Finset A)) (j : ℕ) (hj : 2 ≤ j) (hT : T.card=2*j+1)
    (w : Finset A → ℚ) (hw : ∀ S ∈ F,0≤w S) (h : ∀ S ∈ F,(T \ S).card=j) :
    ∃ x ∈ T, (2/5 : ℚ)*(∑ S ∈ F,w S) ≤ ∑ S ∈ F.filter (fun S => x ∉ S),w S := by
  have hn : T.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨x,hx,H⟩ := missing_point_weight_average T hn F j w h
  refine ⟨x,hx,?_⟩
  have Hj : (2 : ℚ) ≤ j := by exact_mod_cast hj
  have HC : (T.card : ℚ)=2*(j : ℚ)+1 := by exact_mod_cast hT
  have Hpos : 0 < (T.card : ℚ) := by exact_mod_cast Finset.card_pos.mpr hn
  have hW : 0 ≤ ∑ S ∈ F,w S := Finset.sum_nonneg hw
  apply (mul_le_mul_iff_left₀ Hpos).mp
  calc
    _ = ((T.card : ℚ)*(2/5))*(∑ S ∈ F,w S) := by ring
    _ ≤ (j : ℚ)*(∑ S ∈ F,w S) := mul_le_mul_of_nonneg_right (by rw [HC]; linarith) hW
    _ ≤ _ := by simpa only [mul_comm (T.card : ℚ)] using H

#print axioms pivotal_selection_twoIntersecting
#print axioms twoIntersecting_pair_subset

end HTTrees
