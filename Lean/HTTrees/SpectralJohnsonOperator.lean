module

public import HTTrees.SpectralJohnsonCounting

@[expose] public section

namespace HTTrees

open scoped BigOperators

variable {V K : Type*} [DecidableEq V] [Field K] [CharZero K]

def johnsonSum (U : Finset V) (f : Finset V→K) (A : Finset V) : K :=
  ∑ x∈A, ∑ y∈U \ A, f (insert y (A.erase x))

theorem harmonic_entering_sum {U A : Finset V} (hA : A⊆U) {i : ℕ} {f : Finset V→K}
    (hf : SliceHarmonic U (i+1) f) :
    (∑ z∈U \ A, liftSlice i (fun B=>f (insert z B)) A)=
      -(↑(i+1):K)*liftSlice (i+1) f A := by
  have E (B : Finset V) (hB : B∈A.powersetCard i) :
      (∑ z∈U \ A,f (insert z B))=-(∑ z∈A \ B,f (insert z B)) := by
    obtain ⟨hb,hi⟩ := Finset.mem_powersetCard.mp hB
    have H := hf B (hb.trans hA) (by omega)
    rw [← show B.card+1=i+1 by omega,upperSliceSum_succ_insert (hb.trans hA)] at H
    have dis : Disjoint (U \ A) (A \ B) := by
      exact Finset.disjoint_left.mpr fun x hx hy=>(Finset.mem_sdiff.mp hx).2 (Finset.mem_sdiff.mp hy).1
    have eq : (U \ A) ∪ (A \ B)=U \ B := by
      ext x
      simp only [Finset.mem_union,Finset.mem_sdiff]
      have ea : x∈A → x∈U := fun h=>hA h
      have eb : x∈B → x∈A := fun h=>hb h
      tauto
    rw [← eq,Finset.sum_union dis] at H
    exact eq_neg_of_add_eq_zero_left H
  unfold liftSlice
  rw [Finset.sum_comm]
  rw [Finset.sum_congr rfl E,Finset.sum_neg_distrib,neg_mul]
  exact congrArg Neg.neg (sum_insert_lift_inside A i f)

/-- On a harmonic degree i+1, the unnormalized single-swap operator is
multiplication by (k-i-1)(m-k) − (k-i)(i+1). -/
theorem johnsonSum_harmonic_lift {U A : Finset V} (hA : A⊆U) {i : ℕ}
    {f : Finset V→K} (hf : SliceHarmonic U (i+1) f) :
    johnsonSum U (liftSlice (i+1) f) A=
      ((↑(A.card-(i+1)):K)*(↑(U.card-A.card):K)-
        (↑(A.card-i):K)*(↑(i+1):K))*liftSlice (i+1) f A := by
  unfold johnsonSum
  rw [Finset.sum_comm]
  have E (z : V) (hz : z∈U \ A) :
      (∑ x∈A,liftSlice (i+1) f (insert z (A.erase x)))=
      (↑(A.card-(i+1)):K)*liftSlice (i+1) f A+
        (↑(A.card-i):K)*liftSlice i (fun T=>f (insert z T)) A := by
    have eq (x : V) (hx : x∈A) :
        liftSlice (i+1) f (insert z (A.erase x))=
          liftSlice (i+1) f (A.erase x)+liftSlice i (fun T=>f (insert z T)) (A.erase x) :=
      sliceLift_insert_succ (fun h=>(Finset.mem_sdiff.mp hz).2 (Finset.mem_of_mem_erase h)) _ _
    rw [Finset.sum_congr rfl eq,Finset.sum_add_distrib,sliceLift_erase_sum,sliceLift_erase_sum]
  rw [Finset.sum_congr rfl E,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,
    Finset.card_sdiff_of_subset hA,← Finset.mul_sum,harmonic_entering_sum hA hf]
  ring

#print axioms johnsonSum_harmonic_lift

end HTTrees
