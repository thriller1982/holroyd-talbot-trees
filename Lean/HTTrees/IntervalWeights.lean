module

public import HTTrees.IntervalPartition
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

namespace HTTrees

open scoped BigOperators

variable {R : Type*} [CommSemiring R]

private theorem powerset_weight {T : Finset ℕ} (z : R) :
    (∑ A ∈ T.powerset, z ^ A.card) = (z+1) ^ T.card := by
  simpa using (Finset.prod_add (fun _ : ℕ => z) (fun _ : ℕ => (1 : R)) T).symm

theorem markerInterval_weight {P : Finset (Finset ℕ)} {m : ℕ} {B : Finset ℕ}
    (hB : B ∈ prefixMarkers P m) (z : R) :
    (∑ s ∈ markerInterval m B, z ^ s.card) =
      z ^ B.card * (z+1)^(m-B.card) := by
  obtain ⟨_,_,hd⟩ := Finset.mem_filter.mp hB
  let T := Finset.range (m-B.card)
  have hd' : Disjoint B T := hd.mono_right (Finset.range_subset_range.mpr (Nat.le_succ _))
  have hinj : Set.InjOn (fun A : Finset ℕ => B ∪ A) (↑T.powerset : Set (Finset ℕ)) := by
    intro A hA C hC he
    have H (S : Finset ℕ) (hS : S ∈ T.powerset) : (B∪S) \ B = S := by
      have h := hd'.mono_right (Finset.mem_powerset.mp hS)
      ext i
      simp only [Finset.mem_sdiff,Finset.mem_union]
      exact ⟨fun ⟨h₁,h₂⟩ => h₁.resolve_left h₂,fun h₁ =>
        ⟨Or.inr h₁,fun h₂ => Finset.disjoint_left.mp h h₂ h₁⟩⟩
    exact (H A hA).symm.trans ((congrArg (fun S : Finset ℕ => S \ B) he).trans (H C hC))
  change (∑ s ∈ T.powerset.image (fun A => B∪A), z ^ s.card) = _
  rw [Finset.sum_image hinj,← Finset.card_range (m-B.card),← powerset_weight,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro A hA
  rw [Finset.card_union_of_disjoint (hd'.mono_right (Finset.mem_powerset.mp hA)),pow_add]

/-- Weighted interval partition used for the normalized face polynomial. -/
theorem boundedFaces_weight_partition (P : Finset (Finset ℕ)) (m : ℕ)
    (hdown : DownwardFaces P) (hshift : ShiftedFaces P) (hExt : FacesExtendTo P m) (z : R) :
    (∑ s ∈ P.filter (fun s => s.card ≤ m), z^s.card) =
      ∑ B ∈ prefixMarkers P m, z^B.card * (z+1)^(m-B.card) := by
  rw [boundedFaces_partition P m hdown hshift hExt, Finset.sum_biUnion (markerIntervals_pairwise_disjoint P m)]
  exact Finset.sum_congr rfl (fun _ hB => markerInterval_weight hB z)

#print axioms boundedFaces_weight_partition

end HTTrees
