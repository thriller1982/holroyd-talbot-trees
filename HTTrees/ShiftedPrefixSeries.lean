module

public import HTTrees.ShiftedPrefixPatterns
public import HTTrees.ForestMomentSubstitution

@[expose] public section

namespace HTTrees

open PowerSeries ForestAnalytic
open scoped PowerSeries

noncomputable def shiftedFaceSeries (P : Finset (Finset ℕ)) : ℚ⟦X⟧ :=
  ∑ A ∈ P, X^A.card

theorem coeff_shiftedFaceSeries (P : Finset (Finset ℕ)) (k : ℕ) :
    coeff k (shiftedFaceSeries P) = (shiftedRank P k).card := by
  classical
  simp only [shiftedFaceSeries,map_sum,coeff_X_pow,shiftedRank,Finset.card_filter,eq_comm (a:=k)]
  push_cast
  rfl

theorem shiftedTail_zero (P : Finset (Finset ℕ)) : shiftedTail P 0 = P := by
  simp [shiftedTail]

theorem coeff_shiftedTail_step {P : Finset (Finset ℕ)} {m q k : ℕ}
    (hdown : DownwardFaces P) (hshift : ShiftedFaces P) (hext : FacesExtendTo P m)
    (hm : q+k ≤ m) :
    coeff k (shiftedFaceSeries (shiftedTail P q)) =
      coeff k ((1+X)*shiftedFaceSeries (shiftedTail P (q+1))) := by
  rw [add_mul,one_mul,map_add]
  cases k with
  | zero =>
    rw [coeff_zero_X_mul,add_zero,coeff_shiftedFaceSeries,coeff_shiftedFaceSeries]
    have H : shiftedRank (shiftedTail P q) 0 = shiftedRank (shiftedTail P (q+1)) 0 := by
      ext A
      simp only [shiftedRank,shiftedTail,Finset.mem_filter,Finset.card_eq_zero]
      constructor <;> rintro ⟨⟨hA,hdis⟩,rfl⟩ <;> simp [hA]
    rw [H]
  | succ k =>
    rw [coeff_succ_X_mul,coeff_shiftedFaceSeries,coeff_shiftedFaceSeries,coeff_shiftedFaceSeries]
    exact_mod_cast shiftedTail_rank_succ_step hdown hshift hext (show q+1+k ≤ m by omega)

theorem coeff_congr_prefix_mul_right {P Q W : ℚ⟦X⟧} {k : ℕ}
    (h : ∀ i ≤ k, coeff i P = coeff i Q) :
    coeff k (P*W) = coeff k (Q*W) := by
  rw [coeff_mul,coeff_mul]
  apply Finset.sum_congr rfl
  intro i hi
  have H := Finset.mem_antidiagonal.mp hi
  rw [h i.1 (by omega)]

theorem coeff_congr_prefix_mul_left {P Q W : ℚ⟦X⟧} {k : ℕ}
    (h : ∀ i ≤ k, coeff i P = coeff i Q) :
    coeff k (W*P) = coeff k (W*Q) := by
  rw [mul_comm W P,mul_comm W Q]
  exact coeff_congr_prefix_mul_right h

theorem coeff_shiftedTail_mul_one_add {P : Finset (Finset ℕ)} {m q k : ℕ}
    (hdown : DownwardFaces P) (hshift : ShiftedFaces P) (hext : FacesExtendTo P m)
    (hm : q+k ≤ m) :
    coeff k (shiftedFaceSeries P) =
      coeff k ((1+X)^q*shiftedFaceSeries (shiftedTail P q)) := by
  induction q generalizing k with
  | zero => simp [shiftedTail_zero]
  | succ q ih =>
    rw [ih (show q+k ≤ m by omega),pow_succ,mul_assoc]
    exact coeff_congr_prefix_mul_left (fun i hi =>
      coeff_shiftedTail_step hdown hshift hext (show q+i ≤ m by omega))

theorem coeff_shiftedTail_divide {P : Finset (Finset ℕ)} {m q k : ℕ}
    (hdown : DownwardFaces P) (hshift : ShiftedFaces P) (hext : FacesExtendTo P m)
    (hm : q+k ≤ m) :
    coeff k (geom (-1)^q * shiftedFaceSeries P) =
      coeff k (shiftedFaceSeries (shiftedTail P q)) := by
  calc
    _ = coeff k (geom (-1)^q * ((1+X)^q * shiftedFaceSeries (shiftedTail P q))) :=
      coeff_congr_prefix_mul_left (fun i hi =>
        coeff_shiftedTail_mul_one_add hdown hshift hext (show q+i ≤ m by omega))
    _ = _ := by
      rw [← mul_assoc,← mul_pow,mul_comm (geom (-1)),one_add_X_mul_geom_neg,one_pow,one_mul]

private theorem one_sub_toZ : 1-ForestAnalytic.toZ = geom (-1) := by
  have H : (1+X)*(1-ForestAnalytic.toZ) = 1 := by rw [mul_sub,mul_one,toZ_cancel,add_sub_cancel_right]
  calc
    _ = (geom (-1)*(1+X))*(1-ForestAnalytic.toZ) := by rw [mul_comm (geom (-1)),one_add_X_mul_geom_neg,one_mul]
    _ = _ := by rw [mul_assoc,H,mul_one]

/-- Prefix-pattern counts for shifted complexes with the extension
bound, in the coefficient form used in the paper. -/
theorem shiftedPattern_coefficient {P : Finset (Finset ℕ)} {m q k : ℕ}
    (hdown : DownwardFaces P) (hshift : ShiftedFaces P) (hext : FacesExtendTo P m)
    {S : Finset ℕ} (hS : S ⊆ Finset.range q) (hk : S.card ≤ k)
    (hm : q+(k-S.card) ≤ m) :
    ((shiftedPattern P q k S).card : ℚ) = coeff k
      (shiftedFaceSeries P * momentSubst (X^S.card*(1-X)^(q-S.card))) := by
  rw [shiftedPattern_card hdown hshift hext hS hk hm,← coeff_shiftedFaceSeries,
    ← coeff_shiftedTail_divide hdown hshift hext hm]
  have hSq : S.card ≤ q := by simpa using Finset.card_le_card hS
  have H : momentSubst (X^S.card*(1-X)^(q-S.card)) = X^S.card*geom (-1)^q := by
    rw [map_mul,map_pow,map_pow,map_sub,map_one,momentSubst_X,one_sub_toZ,ForestAnalytic.toZ,mul_pow,
      mul_assoc,← pow_add,Nat.add_sub_of_le hSq]
  rw [H,show shiftedFaceSeries P * (X^S.card*geom (-1)^q) =
    X^S.card*(geom (-1)^q*shiftedFaceSeries P) by ac_rfl,
    coeff_X_pow_mul',ite_eq_left hk]

#print axioms shiftedPattern_coefficient

end HTTrees
