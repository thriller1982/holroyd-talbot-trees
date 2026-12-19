module

public import HTTrees.SpectralDisjointOperator

@[expose] public section

namespace HTTrees

open scoped BigOperators

variable {V K : Type*} [DecidableEq V] [Field K] [CharZero K]

def sliceDot (U : Finset V) (k : ℕ) (f g : Finset V→K) : K :=
  (∑ A∈U.powersetCard k, f A*g A)/(U.card.choose k:K)

theorem sliceDisjoint_filter (U A : Finset V) (k : ℕ) :
    (U \ A).powersetCard k=(U.powersetCard k).filter (Disjoint A) := by
  ext t
  rw [Finset.mem_filter,Finset.mem_powersetCard,Finset.mem_powersetCard]
  constructor
  · rintro ⟨ht,hi⟩
    exact ⟨⟨ht.trans Finset.sdiff_subset,hi⟩,Finset.disjoint_left.mpr
      (fun z hz hzt=>(Finset.mem_sdiff.mp (ht hzt)).2 hz)⟩
  · rintro ⟨⟨ht,hi⟩,dis⟩
    exact ⟨fun z hz=>Finset.mem_sdiff.mpr ⟨ht hz,fun h=>Finset.disjoint_left.mp dis h hz⟩,hi⟩

theorem choose_disjoint_pair_symm (n k h : ℕ) (hh : k+h≤n) :
    n.choose h*(n-h).choose k=n.choose k*(n-k).choose h := by
  have E := Nat.choose_mul (n:=n) (k:=k+h) (s:=h) (by omega)
  have F := Nat.choose_mul (n:=n) (k:=k+h) (s:=k) (by omega)
  rw [show k+h-h=k by omega] at E
  rw [show k+h-k=h by omega] at F
  have S : (k+h).choose h=(k+h).choose k := by
    have H := Nat.choose_symm (show h≤k+h by omega)
    rw [show k+h-h=k by omega] at H
    exact H.symm
  exact E.symm.trans ((congrArg (n.choose (k+h)*·) S).trans F)

/-- The disjointness averages on two slices are adjoints with respect
to the respective uniform probability inner products. -/
theorem disjointAverage_adjoint (U : Finset V) (k h : ℕ) (hkh : k+h≤U.card)
    (f g : Finset V→K) :
    sliceDot U h (disjointAverage U k f) g=sliceDot U k f (disjointAverage U h g) := by
  let N := U.card
  have L (A : Finset V) (hA : A∈U.powersetCard h) :
      disjointAverage U k f A=(∑ B∈U.powersetCard k, if Disjoint A B then f B else 0)/((N-h).choose k:K) := by
    obtain ⟨ha,hc⟩ := Finset.mem_powersetCard.mp hA
    rw [disjointAverage,sliceDisjoint_filter,Finset.sum_filter,Finset.card_sdiff_of_subset ha,hc]
  have R (B : Finset V) (hB : B∈U.powersetCard k) :
      disjointAverage U h g B=(∑ A∈U.powersetCard h, if Disjoint B A then g A else 0)/((N-k).choose h:K) := by
    obtain ⟨hb,hc⟩ := Finset.mem_powersetCard.mp hB
    rw [disjointAverage,sliceDisjoint_filter,Finset.sum_filter,Finset.card_sdiff_of_subset hb,hc]
  unfold sliceDot
  rw [Finset.sum_congr rfl fun A hA=>congrArg (·*g A) (L A hA),
    Finset.sum_congr rfl fun B hB=>congrArg (f B*·) (R B hB)]
  have sd (S : Finset (Finset V)) (u : Finset V→K) (a : K) :
      ∑ x∈S,u x/a=(∑ x∈S,u x)/a := by simp only [div_eq_mul_inv,Finset.sum_mul]
  simp only [div_mul_eq_mul_div₀,← mul_div_assoc,sd,div_div]
  change (_ / (((N-h).choose k:K)*(N.choose h:K))) =
    (_ / (((N-k).choose h:K)*(N.choose k:K)))
  have H := congrArg (fun z:ℕ=>(z:K)) (choose_disjoint_pair_symm N k h hkh)
  push_cast at H
  rw [mul_comm ((N-h).choose k:K),H,mul_comm (N.choose k:K)]
  congr 1
  simp only [Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro B hB
  apply Finset.sum_congr rfl
  intro A hA
  simp only [disjoint_comm (a:=B) (b:=A)]
  split <;> simp

#print axioms disjointAverage_adjoint

end HTTrees
