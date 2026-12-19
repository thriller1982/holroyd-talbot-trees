module

public import HTTrees.SpectralDisjointOperator

@[expose] public section

namespace HTTrees

open scoped BigOperators

variable {V K : Type*} [DecidableEq V] [Field K] [CharZero K]

theorem sliceLift_erase_sum (A : Finset V) (i : ℕ) (f : Finset V→K) :
    (∑ z∈A, liftSlice i f (A.erase z))=(↑(A.card-i):K)*liftSlice i f A := by
  let T := A.powersetCard i
  have E (z : V) : (A.erase z).powersetCard i=T.filter (z∉·) := by
    ext B
    simp only [Finset.mem_powersetCard,Finset.mem_filter,T]
    constructor
    · rintro ⟨hb,hk⟩
      exact ⟨⟨hb.trans (Finset.erase_subset _ _),hk⟩,fun h=>Finset.notMem_erase z A (hb h)⟩
    · rintro ⟨⟨hb,hk⟩,h⟩
      exact ⟨fun x hx=>Finset.mem_erase.mpr ⟨fun e=>h (e ▸ hx),hb hx⟩,hk⟩
  simp only [liftSlice,E,Finset.sum_filter]
  rw [Finset.sum_comm,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro B hB
  have H := Finset.mem_powersetCard.mp hB
  rw [← Finset.sum_filter,show A.filter (·∉B)=A \ B from by ext x; simp [Finset.mem_sdiff],Finset.sum_const,nsmul_eq_mul,
    Finset.card_sdiff_of_subset H.1,H.2]

theorem sliceLift_insert_succ {A : Finset V} {z : V} (hz : z∉A) (i : ℕ) (f : Finset V→K) :
    liftSlice (i+1) f (insert z A)=liftSlice (i+1) f A+liftSlice i (fun B=>f (insert z B)) A := by
  have dis : Disjoint (A.powersetCard (i+1)) ((A.powersetCard i).image (insert z)) := by
    apply Finset.disjoint_left.mpr
    intro B h1 h2
    obtain ⟨C,hC,rfl⟩ := Finset.mem_image.mp h2
    exact hz ((Finset.mem_powersetCard.mp h1).1 (Finset.mem_insert_self _ _))
  have inj : Set.InjOn (fun B : Finset V=>insert z B) (↑(A.powersetCard i) : Set (Finset V)) := by
    intro B hB C hC h
    have H := congrArg (fun t : Finset V=>t.erase z) h
    rwa [Finset.erase_insert (fun e=>hz ((Finset.mem_powersetCard.mp hB).1 e)),
      Finset.erase_insert (fun e=>hz ((Finset.mem_powersetCard.mp hC).1 e))] at H
  unfold liftSlice
  rw [Finset.powersetCard_succ_insert hz,Finset.sum_union dis,Finset.sum_image inj]

theorem upperSliceSum_succ_insert {U A : Finset V} (hA : A⊆U) (f : Finset V→K) :
    upperSliceSum U (A.card+1) f A=∑ z∈U \ A,f (insert z A) := by
  unfold upperSliceSum
  rw [← Finset.sum_filter,Finset.filter_powersetCard_subset A U _ hA (by omega),
    show A.card+1-A.card=1 by omega,Finset.powersetCard_one,Finset.map_eq_image,Finset.image_image]
  have E : (fun z : V => ({z}:Finset V)∪A)=(fun z=>insert z A) := by
    funext z
    simp
  change (∑ z∈(U \ A).image (fun z => ({z}:Finset V)∪A),f z)=_
  rw [E]
  rw [Finset.sum_image]
  intro x hx y hy he
  have notA : x∉A := (Finset.mem_sdiff.mp hx).2
  have hxI : x∈insert x A := Finset.mem_insert_self x A
  change insert x A=insert y A at he
  have hxy : x∈insert y A := he ▸ hxI
  exact (Finset.mem_insert.mp hxy).resolve_right notA

/-- Count a lifted harmonic's entering terms inside the current slice.
Each i-face is counted once for each of its i vertices. -/
theorem sum_insert_lift_inside (A : Finset V) (i : ℕ) (f : Finset V→K) :
    (∑ T∈A.powersetCard i, ∑ z∈A \ T,f (insert z T))=
      (↑(i+1):K)*liftSlice (i+1) f A := by
  have H (T : Finset V) (hT : T∈A.powersetCard i) := upperSliceSum_succ_insert
    (Finset.mem_powersetCard.mp hT).1 f
  calc
    _ = ∑ T∈A.powersetCard i, upperSliceSum A (i+1) f T := by
      apply Finset.sum_congr rfl
      intro T hT
      simpa only [(Finset.mem_powersetCard.mp hT).2] using (H T hT).symm
    _ = _ := by
      unfold upperSliceSum liftSlice
      rw [Finset.sum_comm,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro S hS
      have hs := Finset.mem_powersetCard.mp hS
      have E : (A.powersetCard i).filter (·⊆S)=S.powersetCard i := by
        ext B
        simp only [Finset.mem_filter,Finset.mem_powersetCard]
        exact ⟨fun h=>⟨h.2,h.1.2⟩,fun h=>⟨⟨h.1.trans hs.1,h.2⟩,h.1⟩⟩
      rw [← Finset.sum_filter,E,Finset.sum_const,nsmul_eq_mul,Finset.card_powersetCard,hs.2,
        Nat.choose_succ_self_right]

#print axioms sliceLift_erase_sum
#print axioms sum_insert_lift_inside

end HTTrees
