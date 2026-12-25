module

public import HTTrees.SpectralHarmonic

@[expose] public section

namespace HTTrees

open scoped BigOperators

variable {V K : Type*} [DecidableEq V] [Field K] [CharZero K]

def liftSlice (i : ℕ) (f : Finset V→K) (s : Finset V) : K :=
  ∑ t∈s.powersetCard i,f t

def disjointAverage (U : Finset V) (k : ℕ) (f : Finset V→K) (A : Finset V) : K :=
  (∑ B∈(U \ A).powersetCard k,f B)/((U \ A).card.choose k:K)

theorem sliceLift_sum_lifts {U : Finset V} {i k : ℕ} (hik : i≤k) (f : Finset V→K) :
    (∑ B∈U.powersetCard k,liftSlice i f B)=
    (U.card-i).choose (k-i) * (liftSlice i f U) := by
  let s := U.powersetCard i
  have E (B : Finset V) (hB : B∈U.powersetCard k) :
      B.powersetCard i=s.filter (·⊆B) := by
    have H := (Finset.mem_powersetCard.mp hB).1
    ext z
    constructor
    · intro hz
      obtain ⟨hzB,hi⟩ := Finset.mem_powersetCard.mp hz
      exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨hzB.trans H,hi⟩,hzB⟩
    · intro hz
      obtain ⟨hz,hzB⟩ := Finset.mem_filter.mp hz
      exact Finset.mem_powersetCard.mpr ⟨hzB,(Finset.mem_powersetCard.mp hz).2⟩
  have S (t : Finset V) (ht : t∈s) :
      (∑ B∈U.powersetCard k,if t⊆B then f t else 0)=((U.card-i).choose (k-i):K)*f t := by
    obtain ⟨htD,hti⟩ := Finset.mem_powersetCard.mp ht
    rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,Finset.card_filter_powersetCard_subset _ _ _ htD
      (hti.symm ▸ hik),hti]
  unfold liftSlice
  trans ∑ B∈U.powersetCard k, ∑ t∈s, if t⊆B then f t else 0
  · apply Finset.sum_congr rfl
    intro B hB
    rw [E B hB,Finset.sum_filter]
  rw [Finset.sum_comm,Finset.mul_sum]
  exact Finset.sum_congr rfl S

/-- The bipartite disjointness operator sends a lifted harmonic to the
same harmonic lift on the opposite slice. The multiplier is the signed
ratio of two binomial counts, equivalent to the falling-factorial ratio. -/
theorem disjointAverage_harmonic_lift {U A : Finset V} (hA : A⊆U) {i k : ℕ} (hik : i≤k)
    {f : Finset V→K} (hf : SliceHarmonic U i f) :
    disjointAverage U k (liftSlice i f) A=
      ((-1:K)^i*((U.card-A.card-i).choose (k-i):K)/((U.card-A.card).choose k:K))*liftSlice i f A := by
  have E : (U \ A).powersetCard i=(U.powersetCard i).filter (Disjoint A) := by
    ext t
    rw [Finset.mem_filter,Finset.mem_powersetCard,Finset.mem_powersetCard]
    constructor
    · rintro ⟨ht,hi⟩
      exact ⟨⟨ht.trans Finset.sdiff_subset,hi⟩,Finset.disjoint_left.mpr
        (fun z hz hzt=>(Finset.mem_sdiff.mp (ht hzt)).2 hz)⟩
    · rintro ⟨⟨ht,hi⟩,dis⟩
      exact ⟨fun z hz=>Finset.mem_sdiff.mpr ⟨ht hz,fun h=>Finset.disjoint_left.mp dis h hz⟩,hi⟩
  have Har : liftSlice i f (U \ A)=(-1:K)^i*liftSlice i f A := by
    unfold liftSlice
    rw [E,Finset.sum_filter]
    exact sliceHarmonic_disjoint_complement hf hA
  unfold disjointAverage
  rw [sliceLift_sum_lifts hik,Har,Finset.card_sdiff_of_subset hA]
  ring

#print axioms disjointAverage_harmonic_lift

end HTTrees
