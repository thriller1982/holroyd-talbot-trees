module

public import HTTrees.ForestArmConstants

@[expose] public section

namespace HTTrees.ForestAnalytic

open PowerSeries
open scoped BigOperators PowerSeries

variable {ι : Type*}

theorem coeffNN_sum (s : Finset ι) (f : ι → ℚ⟦X⟧)
    (h : ∀ i ∈ s, CoeffNN (f i)) : CoeffNN (∑ i ∈ s, f i) := by
  intro n
  rw [map_sum]
  exact Finset.sum_nonneg fun i hi => h i hi n

theorem smoothNN_sum (s : Finset ι) (f : ι → ℚ⟦X⟧)
    (h : ∀ i ∈ s, SmoothNN (f i)) : SmoothNN (∑ i ∈ s, f i) := by
  unfold SmoothNN
  rw [Finset.sum_mul]
  exact coeffNN_sum s _ h

theorem coeffNN_prod (s : Finset ι) (f : ι → ℚ⟦X⟧)
    (h : ∀ i ∈ s, CoeffNN (f i)) : CoeffNN (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using coeffNN_one
  | @insert i U hi ih =>
    rw [Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).mul
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem coeffNN_prod_difference (s : Finset ι) (f g : ι → ℚ⟦X⟧)
    (hg : ∀ i ∈ s, CoeffNN (g i)) (h : ∀ i ∈ s, CoeffNN (f i-g i)) :
    CoeffNN ((∏ i ∈ s, f i) - ∏ i ∈ s, g i) := by
  classical
  have hf (i : ι) (hi : i ∈ s) : CoeffNN (f i) := by
    simpa only [sub_add_cancel] using (h i hi).add (hg i hi)
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty,sub_self]; exact coeffNN_zero
  | @insert i U hi ih =>
    rw [Finset.prod_insert hi,Finset.prod_insert hi,
      show f i * (∏ j ∈ U, f j) - g i * (∏ j ∈ U, g j) =
        f i * ((∏ j ∈ U, f j) - (∏ j ∈ U, g j)) +
          (f i-g i)*(∏ j ∈ U, g j) by ring]
    have hU (j : ι) (hj : j ∈ U) : j ∈ insert i U := Finset.mem_insert_of_mem hj
    exact ((hf i (Finset.mem_insert_self _ _)).mul
      (ih (fun j hj => hg j (hU j hj)) (fun j hj => h j (hU j hj))
        (fun j hj => hf j (hU j hj)))).add
      ((h i (Finset.mem_insert_self _ _)).mul (coeffNN_prod U g fun j hj => hg j (hU j hj)))

variable [DecidableEq ι]

theorem erase_prod_insert_of_mem (s : Finset ι) (f : ι → ℚ⟦X⟧) {i j : ι}
    (hi : i ∉ s) (hj : j ∈ s) :
    (∏ k ∈ (insert i s).erase j, f k) = f i * ∏ k ∈ s.erase j, f k := by
  have hne : i ≠ j := fun e => hi (e.symm ▸ hj)
  rw [Finset.erase_insert_of_ne hne,Finset.prod_insert]
  exact fun H => hi (Finset.mem_of_mem_erase H)

noncomputable def armSum (s : Finset ι) (f : ι → ℚ⟦X⟧) : ℚ⟦X⟧ :=
  ∑ i ∈ s, ∏ k ∈ s.erase i, f k

theorem armSum_insert (s : Finset ι) (f : ι → ℚ⟦X⟧) {i : ι} (hi : i ∉ s) :
    armSum (insert i s) f = (∏ k ∈ s, f k) + f i * armSum s f := by
  unfold armSum
  rw [Finset.sum_insert hi,Finset.erase_insert hi,Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun j hj => erase_prod_insert_of_mem s f hi hj

/-- Bounding the full product difference by the sum of single-arm
derivatives at the larger factors. -/
theorem armSum_upper (s : Finset ι) (R : ι → ℚ⟦X⟧)
    (hR : ∀ i ∈ s, CoeffNN (R i)) :
    CoeffNN (X*armSum s (fun i => R i+X) -
      ((∏ i ∈ s, (R i+X)) - (∏ i ∈ s, R i))) := by
  let P := fun i => R i+X
  have hP (i : ι) (hi : i ∈ s) : CoeffNN (P i) := (hR i hi).add coeffNN_X
  change CoeffNN (X*armSum s P - ((∏ i ∈ s, P i) - (∏ i ∈ s, R i)))
  induction s using Finset.induction_on with
  | empty => simp [armSum,coeffNN_zero]
  | @insert i U hi ih =>
    rw [armSum_insert U P hi,Finset.prod_insert hi,Finset.prod_insert hi]
    have HP : P i = R i+X := rfl
    have H :
        X*((∏ k ∈ U, P k)+P i*armSum U P) -
          (P i*(∏ k ∈ U, P k)-R i*(∏ k ∈ U, R k)) =
        P i*(X*armSum U P-((∏ k ∈ U, P k)-(∏ k ∈ U, R k))) +
        X*((∏ k ∈ U, P k)-(∏ k ∈ U, R k)) := by linear_combination -(∏ k ∈ U, R k)*HP
    rw [H]
    exact ((hP i (Finset.mem_insert_self _ _)).mul
      (ih (fun j hj => hR j (Finset.mem_insert_of_mem hj))
        (fun j hj => hP j (Finset.mem_insert_of_mem hj)))).add
      (coeffNN_X.mul (coeffNN_prod_difference U P R
        (fun j hj => hR j (Finset.mem_insert_of_mem hj))
        (fun j _ => by change CoeffNN (R j+X-R j); rw [add_sub_cancel_left]; exact coeffNN_X)))

/-- Keeping only the linear terms of the expansion gives a lower
bound at the smaller factors. -/
theorem armSum_lower (s : Finset ι) (R : ι → ℚ⟦X⟧)
    (hR : ∀ i ∈ s, CoeffNN (R i)) :
    CoeffNN ((∏ i ∈ s, (R i+X)) - (∏ i ∈ s, R i) - X*armSum s R) := by
  let P := fun i => R i+X
  change CoeffNN ((∏ i ∈ s, P i) - (∏ i ∈ s, R i) - X*armSum s R)
  induction s using Finset.induction_on with
  | empty => simp [armSum,coeffNN_zero]
  | @insert i U hi ih =>
    rw [armSum_insert U R hi,Finset.prod_insert hi,Finset.prod_insert hi]
    have HP : P i = R i+X := rfl
    have H :
        P i*(∏ k ∈ U, P k)-R i*(∏ k ∈ U, R k) -
          X*((∏ k ∈ U, R k)+R i*armSum U R) =
        R i*((∏ k ∈ U, P k)-(∏ k ∈ U, R k)-X*armSum U R) +
        X*((∏ k ∈ U, P k)-(∏ k ∈ U, R k)) := by linear_combination (∏ k ∈ U, P k)*HP
    rw [H]
    exact ((hR i (Finset.mem_insert_self _ _)).mul
      (ih (fun j hj => hR j (Finset.mem_insert_of_mem hj)))).add
      (coeffNN_X.mul (coeffNN_prod_difference U P R
        (fun j hj => hR j (Finset.mem_insert_of_mem hj))
        (fun j _ => by change CoeffNN (R j+X-R j); rw [add_sub_cancel_left]; exact coeffNN_X)))

/-- Product rule for finitely many indexed factors. -/
theorem differentialE_finset_prod (s : Finset ι) (h : ι → ℚ) (P : ι → ℚ⟦X⟧) :
    differentialE (∑ i ∈ s, h i) (∏ i ∈ s, P i) =
      ∑ i ∈ s, differentialE (h i) (P i) * ∏ k ∈ s.erase i, P k := by
  induction s using Finset.induction_on with
  | empty => simp [differentialE]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.prod_insert hi,differentialE_product,ih,
      Finset.sum_insert hi,Finset.erase_insert hi,Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    rw [erase_prod_insert_of_mem s P hi hj]
    ring

#print axioms armSum_upper
#print axioms armSum_lower
#print axioms differentialE_finset_prod

end HTTrees.ForestAnalytic
