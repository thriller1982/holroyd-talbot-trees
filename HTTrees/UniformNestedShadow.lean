module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace HTTrees

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

/-- A coupling of uniform laws supported on a relation implies the
relative-size lower bound for its image shadow. -/
theorem uniformCoupling_shadowDensity {U A : Finset α} {V B : Finset β} (hA : A⊆U) (hB : B⊆V)
    (K : α→β→ℚ)
    (hK : ∀ i∈U,∀ j∈V,0≤K i j)
    (hRows : ∀ i∈U, ∑ j∈V,K i j=1/(U.card : ℚ))
    (hCols : ∀ j∈V, ∑ i∈U,K i j=1/(V.card : ℚ))
    (hz : ∀ i∈A,∀ j∈V,j∉B → K i j=0) :
    (A.card : ℚ)/(U.card : ℚ)≤(B.card : ℚ)/(V.card : ℚ) := by
  calc
    _ = ∑ i∈A,∑ j∈V,K i j := by
      rw [show (∑ i∈A,∑ j∈V,K i j)=(∑ _i∈A,1/(U.card : ℚ)) from
        Finset.sum_congr rfl fun i hi => hRows i (hA hi)]
      simp [div_eq_mul_inv]
    _ = ∑ j∈B,∑ i∈A,K i j := by
      rw [Finset.sum_comm]
      symm
      apply Finset.sum_subset hB
      exact fun j hj hj' => Finset.sum_eq_zero (fun i hi => hz i hi j hj hj')
    _ ≤ ∑ j∈B,∑ i∈U,K i j := by
      exact Finset.sum_le_sum (fun j hj => Finset.sum_le_sum_of_subset_of_nonneg hA (fun i hi _ => hK i hi j (hB hj)))
    _ = _ := by
      rw [show (∑ j∈B,∑ i∈U,K i j)=(∑ _j∈B,1/(V.card : ℚ)) from
        Finset.sum_congr rfl fun j hj => hCols j (hB hj)]
      simp [div_eq_mul_inv]

/-- A nonempty biregular relation has a uniform coupling, assigning
the same mass to every edge. The two incidence counts can differ. -/
theorem biregular_uniformCoupling (U : Finset α) (V : Finset β)
    (R : α→β→Prop) [DecidableRel R] {du dv : ℕ}
    (hu : U.Nonempty) (hv : V.Nonempty) (d0 : 0<du)
    (hU : ∀ i∈U,(V.filter (R i)).card=du)
    (hV : ∀ j∈V,(U.filter (fun i => R i j)).card=dv) :
    ∃ K : α→β→ℚ,
      (∀ i∈U,∀ j∈V,0≤K i j) ∧
      (∀ i∈U,∑ j∈V,K i j=1/(U.card : ℚ)) ∧
      (∀ j∈V,∑ i∈U,K i j=1/(V.card : ℚ)) ∧ ∀ i j, ¬ R i j → K i j=0 := by
  let K (i : α) (j : β) : ℚ := if R i j then 1/((U.card : ℚ)*du) else 0
  have E : U.card*du=V.card*dv := by
    have H : (∑ i∈U,∑ j∈V,if R i j then (1:ℕ) else 0)=
        ∑ j∈V,∑ i∈U,if R i j then (1:ℕ) else 0 := Finset.sum_comm
    simp only [← Finset.sum_filter,Finset.sum_const,nsmul_one] at H
    have H₁ : (∑ i∈U,(V.filter (R i)).card)=U.card*du := by
      rw [show (∑ i∈U,(V.filter (R i)).card)=(∑ _i∈U,du) from
        Finset.sum_congr rfl (fun i hi => hU i hi)]
      simp [nsmul_eq_mul]
    have H₂ : (∑ j∈V,(U.filter (fun i => R i j)).card)=V.card*dv := by
      rw [show (∑ j∈V,(U.filter (fun i => R i j)).card)=(∑ _j∈V,dv) from
        Finset.sum_congr rfl (fun j hj => hV j hj)]
      simp [nsmul_eq_mul]
    exact H₁.symm.trans (H.trans H₂)
  have C : ((U.card : ℚ)*du)=((V.card : ℚ)*dv) := by exact_mod_cast E
  have du0 : (0:ℚ)<du := by exact_mod_cast d0
  have U0 : (0:ℚ)<U.card := by exact_mod_cast Finset.card_pos.mpr hu
  have V0 : (0:ℚ)<V.card := by exact_mod_cast Finset.card_pos.mpr hv
  have dv0 : (0:ℚ)<dv := pos_of_mul_pos_right (C ▸ mul_pos U0 du0) V0.le
  refine ⟨K,fun i _ j _ => by unfold K; split <;> positivity,?_,?_,fun i j h => if_neg h⟩
  · intro i hi
    have H := hU i hi
    unfold K
    rw [← Finset.sum_filter,Finset.sum_const,H,nsmul_eq_mul]
    field_simp [U0.ne',du0.ne']
  · intro j hj
    have H := hV j hj
    unfold K
    rw [← Finset.sum_filter,Finset.sum_const,H,nsmul_eq_mul,C]
    field_simp [V0.ne',dv0.ne']

#print axioms uniformCoupling_shadowDensity
#print axioms biregular_uniformCoupling

end HTTrees
