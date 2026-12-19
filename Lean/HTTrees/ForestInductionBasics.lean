module

public import HTTrees.ForestStarGraph
public import HTTrees.ForestComponentRanks

@[expose] public section

namespace HTTrees.ForestAnalytic

open PowerSeries
open scoped PowerSeries

variable {V : Type*} [DecidableEq V]

theorem differential_forest_empty (G : SimpleGraph V) (hG : G.IsAcyclic)
    {m : ℤ} (hm : m ≤ 0) :
    SmoothNN (differentialE (-(m : ℚ)) (forestH G ∅ m)) := by
  have H : SmoothNN (differentialE ((Finset.card (∅ : Finset V) : ℚ)-(0 : ℤ))
      (forestH G ∅ 0)) := by
    simp [forestH,scaleAt,differentialE,SmoothNN,coeffNN_zero]
  have had : IsAdmissible G (∅ : Finset V) 0 := fun _ _ => Nat.zero_le _
  have HE := forest_differential_lower_iterated hG had H (-m).toNat
  have he : (0 : ℤ)-(((-m).toNat : ℕ) : ℤ) = m := by omega
  rw [he] at HE
  simpa using HE

/-- An isolated vertex costs exactly one unit of normalization and
leaves the weighted derivative index unchanged. -/
theorem differential_of_isolated {G : SimpleGraph V} {D : Finset V} {x : V}
    (hx : x ∈ D) (hi : ∀ y ∈ D, ¬ G.Adj x y) {m : ℤ} (hm : IsAdmissible G D m)
    (ih : ∀ A ⊆ D, A.card < D.card → ∀ k : ℤ, IsAdmissible G A k →
      SmoothNN (differentialE ((A.card : ℚ)-k) (forestH G A k))) :
    SmoothNN (differentialE ((D.card : ℚ)-m) (forestH G D m)) := by
  have H := ih (D.erase x) (Finset.erase_subset _ _) (Finset.card_erase_lt_of_mem hx) (m-1) (hm.erase x)
  rw [forestH_isolated G D hx hi]
  have hh : ((D.erase x).card : ℚ)+1 = (D.card : ℚ) := by
    exact_mod_cast Finset.card_erase_add_one hx
  have he : ((D.erase x).card : ℚ)-((m-1 : ℤ) : ℚ) = (D.card : ℚ)-m := by
    rw [Int.cast_sub,Int.cast_one,← hh]
    ring
  rwa [he] at H

#print axioms differential_forest_empty
#print axioms differential_of_isolated

end HTTrees.ForestAnalytic
