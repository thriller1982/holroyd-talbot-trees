module

public import HTTrees.IntervalWeights

@[expose] public section

namespace HTTrees

open scoped BigOperators

variable {R : Type*} [CommSemiring R]

/-- At the substitution t = u*z and u*(1+z)=1, each interval contributes
one monomial, and each higher-dimensional face contributes t^m*z^(|s|-m). -/
theorem shifted_scaled_series (P : Finset (Finset ℕ)) (m : ℕ)
    (hdown : DownwardFaces P) (hshift : ShiftedFaces P) (hExt : FacesExtendTo P m)
    (u z : R) (hu : u * (1+z) = 1) :
    u^m * (∑ A ∈ P, z^A.card) =
      (∑ B ∈ prefixMarkers P m, (u*z)^B.card) +
      (∑ A ∈ P.filter (fun A => m < A.card), (u*z)^m * z^(A.card-m)) := by
  classical
  have hp : (∑ A ∈ P, z^A.card) =
      (∑ A ∈ P.filter (fun A => A.card ≤ m), z^A.card) +
        (∑ A ∈ P.filter (fun A => m < A.card), z^A.card) := by
    simpa only [not_le] using (Finset.sum_filter_add_sum_filter_not
      (s := P) (f := fun A => z^A.card) (p := fun A => A.card ≤ m)).symm
  rw [hp,boundedFaces_weight_partition P m hdown hshift hExt,mul_add,Finset.mul_sum,Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro B hB
    have hc : B.card ≤ m := (Finset.mem_filter.mp hB).2.1
    let k := m - B.card
    have he : B.card + k = m := Nat.add_sub_of_le hc
    calc
      _ = (u^B.card * u^k) * (z^B.card * (1+z)^k) := by
        rw [← pow_add, he, add_comm z 1]
      _ = (u*z)^B.card * (u*(1+z))^k := by simp only [mul_pow]; ac_rfl
      _ = _ := by rw [hu,one_pow,mul_one]
  · apply Finset.sum_congr rfl
    intro A hA
    have hc : m ≤ A.card := (Finset.mem_filter.mp hA).2.le
    rw [mul_pow,mul_assoc,← pow_add,Nat.add_sub_of_le hc]

#print axioms shifted_scaled_series

end HTTrees
