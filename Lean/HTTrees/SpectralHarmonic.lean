module

public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

namespace HTTrees

open scoped BigOperators

variable {V K : Type*} [DecidableEq V] [Field K] [CharZero K]

def upperSliceSum (U : Finset V) (i : ℕ) (f : Finset V→K) (s : Finset V) : K :=
  ∑ t ∈ U.powersetCard i, if s⊆t then f t else 0

def SliceHarmonic (U : Finset V) (i : ℕ) (f : Finset V→K) : Prop :=
  ∀ s⊆U, s.card+1=i → upperSliceSum U i f s=0

theorem upperSliceSum_sum_insert (U : Finset V) (i : ℕ) (f : Finset V→K) {s : Finset V} :
    (∑ z ∈ U \ s, upperSliceSum U i f (insert z s)) =
      (↑(i-s.card):K)*upperSliceSum U i f s := by
  unfold upperSliceSum
  rw [Finset.sum_comm,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t ht
  obtain ⟨htU,hti⟩ := Finset.mem_powersetCard.mp ht
  by_cases hs : s⊆t
  · have E : (U \ s).filter (·∈t)=t \ s := by
      ext z
      simp only [Finset.mem_filter,Finset.mem_sdiff]
      exact ⟨fun h=>⟨h.2,h.1.2⟩,fun h=>⟨⟨htU h.1,h.2⟩,h.1⟩⟩
    simp only [Finset.insert_subset_iff,hs,and_true,ite_true]
    rw [← Finset.sum_filter,E,Finset.sum_const,nsmul_eq_mul,Finset.card_sdiff_of_subset hs,hti]
  · have E (z : V) : ¬insert z s⊆t := fun h=>hs ((Finset.subset_insert z s).trans h)
    simp [hs,E]

/-- The immediate harmonic cancellation propagates down to every
strictly lower slice, by summing all one-point extensions. -/
theorem sliceHarmonic_lower {U : Finset V} {i : ℕ} {f : Finset V→K}
    (h : SliceHarmonic U i f) {s : Finset V} (hs : s⊆U) (hsi : s.card<i) :
    upperSliceSum U i f s=0 := by
  let P (d : ℕ) := ∀ t⊆U, i-t.card=d → t.card<i → upperSliceSum U i f t=0
  have E (d : ℕ) : P d := by
    induction d with
    | zero => intro t ht htd hti; omega
    | succ d ih =>
      intro t ht htd hti
      by_cases he : t.card+1=i
      · exact h t ht he
      · have D := upperSliceSum_sum_insert U i f (s:=t)
        have Z : (∑ z ∈ U \ t, upperSliceSum U i f (insert z t))=0 := by
          apply Finset.sum_eq_zero
          intro z hz
          obtain ⟨hzU,hzt⟩ := Finset.mem_sdiff.mp hz
          apply ih (insert z t) (Finset.insert_subset_iff.mpr ⟨hzU,ht⟩)
          · rw [Finset.card_insert_of_notMem hzt]
            omega
          · rw [Finset.card_insert_of_notMem hzt]
            omega
        rw [Z,eq_comm] at D
        exact (mul_eq_zero.mp D).resolve_left (by exact_mod_cast (show i-t.card≠0 by omega))
  exact E _ s hs rfl hsi

private theorem sum_power_sign (S : Finset V) :
    (∑ t∈S.powerset, (-1:K)^t.card)=if S=∅ then 1 else 0 := by
  have E := congrArg (fun z : ℤ=>(z:K)) (Finset.sum_powerset_neg_one_pow_card (x:=S))
  by_cases h : S=∅ <;> simpa [h] using E

/-- Inclusion-exclusion for a harmonic slice. This is the numerator
of the signed multiplier in the bipartite disjointness operator. -/
theorem sliceHarmonic_disjoint_complement {U : Finset V} {i : ℕ} {f : Finset V→K}
    (h : SliceHarmonic U i f) {A : Finset V} (hA : A⊆U) :
    (∑ t ∈ U.powersetCard i, if Disjoint A t then f t else 0) =
      (-1:K)^i*∑ t∈A.powersetCard i,f t := by
  classical
  have S (t : Finset V) :
    (∑ s∈A.powerset, if s⊆t then (-1:K)^s.card else 0)=if Disjoint A t then 1 else 0 := by
    have E : A.powerset.filter (·⊆t)=(A∩t).powerset := by
      ext s
      simp [Finset.subset_inter_iff]
    rw [← Finset.sum_filter,E,sum_power_sign]
    simp [Finset.disjoint_iff_inter_eq_empty]
  calc
    _ = ∑ t ∈ U.powersetCard i, (∑ s∈A.powerset, if s⊆t then (-1:K)^s.card else 0)*f t := by
      apply Finset.sum_congr rfl
      intro t ht
      rw [S]
      split <;> simp
    _ = ∑ s∈A.powerset, (-1:K)^s.card*upperSliceSum U i f s := by
      simp only [Finset.sum_mul,upperSliceSum,Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro s hs
      apply Finset.sum_congr rfl
      intro t ht
      by_cases e : s⊆t <;> simp [e]
    _ = _ := by
      rw [Finset.mul_sum]
      have E : (A.powerset.filter fun s=>s.card=i)=A.powersetCard i := by
        ext s
        simp [Finset.mem_powersetCard]
      rw [← E,Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro s hs
      have hsA := Finset.mem_powerset.mp hs
      by_cases e : s.card=i
      · subst i
        simp only [ite_true]
        congr 1
        unfold upperSliceSum
        rw [Finset.sum_eq_single s]
        · simp
        · intro t ht hne
          rw [if_neg]
          intro H
          exact hne (Finset.eq_of_subset_of_card_le H (by rw [(Finset.mem_powersetCard.mp ht).2])).symm
        · intro hn
          exact (hn (Finset.mem_powersetCard.mpr ⟨hsA.trans hA,rfl⟩)).elim
      · simp only [e,ite_false]
        rcases lt_or_gt_of_ne e with lt|lt
        · rw [sliceHarmonic_lower h (hsA.trans hA) lt,mul_zero]
        · unfold upperSliceSum
          have Z : (∑ t∈U.powersetCard i, if s⊆t then f t else 0)=0 := by
            apply Finset.sum_eq_zero
            intro t ht
            rw [if_neg]
            intro H
            exact (not_le_of_gt lt) ((Finset.card_le_card H).trans_eq (Finset.mem_powersetCard.mp ht).2)
          rw [Z,mul_zero]

#print axioms sliceHarmonic_disjoint_complement

end HTTrees
