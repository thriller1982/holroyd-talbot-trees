module

public import HTTrees.QuotaMixture
public import HTTrees.QuotaAdmissibleCut

@[expose] public section

namespace HTTrees.ForestAnalytic

open PowerSeries
open scoped BigOperators PowerSeries

/-- Count strings up to the cut, with all failure bits after the fixed
quotas. At an equality endpoint that string is included. -/
noncomputable def atomicQuotaLayer : ℕ → ℕ → ℚ → ℚ
  | k, 0, s => if 1≤(2:ℚ)^k*s then 1 else 0
  | 0, b+1, s => if 1≤s then 1 else 0
  | k+1, b+1, s =>
    if s≤1/2 then atomicQuotaLayer k (b+1) (2*s)
    else ((k+(b+1)).choose k : ℚ)+atomicQuotaLayer (k+1) b (2*s-1)
termination_by k b _ => k+b

noncomputable def atomicQuotaMass (H : ℚ⟦X⟧) (k b : ℕ) (s : ℚ) : ℚ :=
  ∑ i∈Finset.range (k+1), coeff i H * atomicQuotaLayer (k-i) b s

theorem atomicQuotaLayer_zero (k b : ℕ) : atomicQuotaLayer k b 0 = 0 := by
  induction n : k+b using Nat.strong_induction_on generalizing k b with
  | ind n ih =>
    cases b with
    | zero => simp [atomicQuotaLayer]
    | succ b =>
      cases k with
      | zero => simp [atomicQuotaLayer]
      | succ k =>
        rw [atomicQuotaLayer,if_pos (by norm_num : (0:ℚ)≤1/2),mul_zero]
        exact ih (k+(b+1)) (by omega) k (b+1) rfl

theorem atomicQuotaLayer_one (k b : ℕ) : atomicQuotaLayer k b 1 = ((k+b).choose k : ℚ) := by
  induction n : k+b using Nat.strong_induction_on generalizing k b with
  | ind n ih =>
    cases b with
    | zero =>
      rw [← n,atomicQuotaLayer,if_pos (by rw [mul_one]; exact one_le_pow₀ (by norm_num)),add_zero,Nat.choose_self]
      norm_num
    | succ b =>
      cases k with
      | zero => simp [atomicQuotaLayer]
      | succ k =>
        rw [← n,atomicQuotaLayer,if_neg (by norm_num : ¬(1:ℚ)≤1/2),show 2*(1:ℚ)-1=1 by norm_num,
          ih (k+1+b) (by omega) (k+1) b rfl,show k+1+(b+1)=k+b+1+1 by omega,Nat.choose_succ_succ]
        push_cast
        rw [show k+(b+1)=k+b+1 by omega,show k+1+b=k+b+1 by omega,add_comm]

theorem atomicQuotaMass_zero (H : ℚ⟦X⟧) (k b : ℕ) : atomicQuotaMass H k b 0 = 0 := by
  simp [atomicQuotaMass,atomicQuotaLayer_zero]

theorem atomicQuotaMass_one (H : ℚ⟦X⟧) (k b : ℕ) : atomicQuotaMass H k b 1 = quotaWeight H k b := by
  unfold atomicQuotaMass quotaWeight phi
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [atomicQuotaLayer_one,show k-i+b=k+b-i by have := Finset.mem_range.mp hi; omega,mul_comm]

theorem atomicQuotaMass_add (H K : ℚ⟦X⟧) (k b : ℕ) (s : ℚ) :
    atomicQuotaMass (H+K) k b s=atomicQuotaMass H k b s+atomicQuotaMass K k b s := by
  simp only [atomicQuotaMass,map_add,add_mul,Finset.sum_add_distrib]

theorem atomicQuotaMass_sub (H K : ℚ⟦X⟧) (k b : ℕ) (s : ℚ) :
    atomicQuotaMass (H-K) k b s=atomicQuotaMass H k b s-atomicQuotaMass K k b s := by
  simp only [atomicQuotaMass,map_sub,sub_mul,Finset.sum_sub_distrib]

theorem atomicQuotaMass_congr {H K : ℚ⟦X⟧} {k : ℕ} (h : ∀ i≤k, coeff i H=coeff i K)
    (b : ℕ) (s : ℚ) : atomicQuotaMass H k b s=atomicQuotaMass K k b s := by
  unfold atomicQuotaMass
  exact Finset.sum_congr rfl (fun i hi => by rw [h i (by have := Finset.mem_range.mp hi; omega)])

theorem atomicQuotaMass_X_mul (H : ℚ⟦X⟧) (k b : ℕ) (s : ℚ) :
    atomicQuotaMass (X*H) (k+1) b s=atomicQuotaMass H k b s := by
  unfold atomicQuotaMass
  rw [show k+1+1=(k+1).succ by omega,Finset.sum_range_succ',coeff_zero_X_mul,zero_mul,add_zero]
  apply Finset.sum_congr rfl
  intro i hi
  rw [coeff_succ_X_mul,show k+1-(i+1)=k-i by omega]

theorem atomicQuotaMass_X_pow_mul (H : ℚ⟦X⟧) (c k b : ℕ) (s : ℚ) :
    atomicQuotaMass (X^c*H) (k+c) b s=atomicQuotaMass H k b s := by
  induction c with
  | zero => simp
  | succ c ih =>
    rw [pow_succ',mul_assoc,show k+(c+1)=k+c+1 by omega,atomicQuotaMass_X_mul,ih]

theorem atomicQuotaMass_rec (H : ℚ⟦X⟧) (k b : ℕ) (s : ℚ) :
    atomicQuotaMass H (k+1) (b+1) s =
      if s≤1/2 then atomicQuotaMass H k (b+1) (2*s)
      else quotaWeight H k (b+1)+atomicQuotaMass H (k+1) b (2*s-1) := by
  classical
  by_cases hs : s≤1/2
  · rw [if_pos hs]
    unfold atomicQuotaMass
    rw [Finset.sum_range_succ,show k+1-(k+1)=0 by omega,atomicQuotaLayer,
      if_neg (by linarith : ¬(1:ℚ)≤s),mul_zero,add_zero]
    apply Finset.sum_congr rfl
    intro i hi
    have H := Finset.mem_range.mp hi
    rw [show k+1-i=(k-i)+1 by omega,atomicQuotaLayer,if_pos hs]
  · rw [if_neg hs]
    unfold atomicQuotaMass quotaWeight phi
    rw [Finset.sum_range_succ (n:=k+1),Finset.sum_range_succ (n:=k+1),
      show k+1-(k+1)=0 by omega]
    have U : atomicQuotaLayer 0 (b+1) s=atomicQuotaLayer 0 b (2*s-1) := by
      cases b with
      | zero =>
        rw [atomicQuotaLayer,atomicQuotaLayer, pow_zero,one_mul]
        congr 1
        exact propext (by constructor <;> intro H <;> linarith)
      | succ b =>
        rw [atomicQuotaLayer,atomicQuotaLayer]
        congr 1
        exact propext (by constructor <;> intro H <;> linarith)
    rw [U,← add_assoc,← Finset.sum_add_distrib]
    apply congrArg (· + coeff (k+1) H * atomicQuotaLayer 0 b (2*s-1))
    apply Finset.sum_congr rfl
    intro i hi
    have H' := Finset.mem_range.mp hi
    rw [show k+1-i=(k-i)+1 by omega,atomicQuotaLayer,if_neg hs,
      show k+(b+1)-i=k-i+(b+1) by omega]
    ring

theorem atomicQuotaMass_eq_at_admissible {p q : ℕ} {s : ℚ} (hs : QuotaAdmissibleCut p q s)
    (H : ℚ⟦X⟧) : atomicQuotaMass H p q s=quotaPrefixMass H p q s := by
  induction hs with
  | zero p q => rw [atomicQuotaMass_zero,quotaPrefixMass_at_zero]
  | one p q => rw [atomicQuotaMass_one,quotaPrefixMass_at_one]
  | @left k b s h ih =>
    rw [atomicQuotaMass_rec,if_pos (by linarith [h.bounds.2] : s/2≤1/2),
      show 2*(s/2)=s by ring,ih,quotaPrefixMass_left_rescale _ _ _ h.bounds.2]
  | @right k b s h ih =>
    rcases eq_or_lt_of_le h.bounds.1 with h0 | hp
    · subst s
      have hcut : (1+(0:ℚ))/2 = 1/2 := by norm_num
      rw [hcut,atomicQuotaMass_rec,quotaPrefixMass,if_pos (le_rfl : (1/2:ℚ)≤1/2),
        if_pos (le_rfl : (1/2:ℚ)≤1/2),show 2*(1/2:ℚ)=1 by norm_num,atomicQuotaMass_one,
        quotaPrefixMass_at_one]
    · rw [atomicQuotaMass_rec,if_neg (by linarith : ¬(1+s)/2≤1/2),
        show 2*((1+s)/2)-1=s by ring,ih,quotaPrefixMass_right_rescale _ _ _ h.bounds.1]

theorem atomicQuotaLayer_bounds (k b : ℕ) (s : ℚ) :
    0≤atomicQuotaLayer k b s ∧ atomicQuotaLayer k b s≤((k+b).choose k : ℚ) := by
  induction n : k+b using Nat.strong_induction_on generalizing k b s with
  | ind n ih =>
    cases b with
    | zero =>
      rw [← n,atomicQuotaLayer,add_zero,Nat.choose_self]
      split <;> norm_num
    | succ b =>
      cases k with
      | zero =>
        rw [← n,atomicQuotaLayer,Nat.choose_zero_right]
        split <;> norm_num
      | succ k =>
        have E : ((k+1+(b+1)).choose (k+1) : ℚ) =
            ((k+(b+1)).choose k : ℚ)+((k+1+b).choose (k+1) : ℚ) := by
          rw [show k+1+(b+1)=k+b+1+1 by omega,Nat.choose_succ_succ,Nat.cast_add,
            show k+(b+1)=k+b+1 by omega,show k+1+b=k+b+1 by omega,add_comm]
        rw [← n,E,atomicQuotaLayer]
        split
        · have H := ih (k+(b+1)) (by omega) k (b+1) (2*s) rfl
          exact ⟨H.1,H.2.trans (le_add_of_nonneg_right (by positivity))⟩
        · have H := ih (k+1+b) (by omega) (k+1) b (2*s-1) rfl
          exact ⟨add_nonneg (by positivity) H.1,add_le_add le_rfl H.2⟩

theorem atomicQuotaLayer_mono (k b : ℕ) : Monotone (atomicQuotaLayer k b) := by
  induction n : k+b using Nat.strong_induction_on generalizing k b with
  | ind n ih =>
    intro s t hst
    cases b with
    | zero =>
      rw [atomicQuotaLayer,atomicQuotaLayer]
      by_cases hs : 1≤(2:ℚ)^k*s
      · rw [if_pos hs,if_pos (hs.trans (mul_le_mul_of_nonneg_left hst (by positivity)))]
      · rw [if_neg hs]; split <;> norm_num
    | succ b =>
      cases k with
      | zero =>
        rw [atomicQuotaLayer,atomicQuotaLayer]
        by_cases hs : (1:ℚ)≤s
        · rw [if_pos hs,if_pos (hs.trans hst)]
        · rw [if_neg hs]; split <;> norm_num
      | succ k =>
        rw [atomicQuotaLayer,atomicQuotaLayer]
        by_cases hs : s≤1/2
        · rw [if_pos hs]
          by_cases ht : t≤1/2
          · rw [if_pos ht]
            exact ih (k+(b+1)) (by omega) k (b+1) rfl (by linarith : 2*s≤2*t)
          · rw [if_neg ht]
            exact (atomicQuotaLayer_bounds k (b+1) (2*s)).2.trans
              (le_add_of_nonneg_right (atomicQuotaLayer_bounds (k+1) b (2*t-1)).1)
        · rw [if_neg hs,if_neg (fun ht => hs (hst.trans ht))]
          exact add_le_add le_rfl (ih (k+1+b) (by omega) (k+1) b rfl (by linarith : 2*s-1≤2*t-1))

theorem atomicQuotaMass_mono {H : ℚ⟦X⟧} (hH : CoeffNN H) (k b : ℕ) :
    Monotone (atomicQuotaMass H k b) := by
  intro s t hst
  exact Finset.sum_le_sum (fun i _ =>
    mul_le_mul_of_nonneg_left (atomicQuotaLayer_mono _ _ hst) (hH _))

theorem atomicQuotaMass_bounds {H : ℚ⟦X⟧} (hH : CoeffNN H) (k b : ℕ) (s : ℚ) :
    0≤atomicQuotaMass H k b s ∧ atomicQuotaMass H k b s≤quotaWeight H k b := by
  unfold atomicQuotaMass quotaWeight phi
  refine ⟨Finset.sum_nonneg (fun i _ => mul_nonneg (hH _) (atomicQuotaLayer_bounds _ _ _).1),?_⟩
  apply Finset.sum_le_sum
  intro i hi
  rw [show k+b-i=k-i+b by have := Finset.mem_range.mp hi; omega]
  exact mul_le_mul_of_nonneg_left (atomicQuotaLayer_bounds _ _ _).2 (hH _)

theorem atomicQuotaMass_mixture (H : ℚ⟦X⟧) (k b : ℕ) (s : ℚ) :
    atomicQuotaMass H k b s =
      ∑ i∈Finset.range (k+1), coeff i H * atomicQuotaMass (X^i) k b s := by
  classical
  unfold atomicQuotaMass
  apply Finset.sum_congr rfl
  intro i hi
  have E : (∑ j∈Finset.range (k+1), coeff j (X^i : ℚ⟦X⟧) * atomicQuotaLayer (k-j) b s) =
      atomicQuotaLayer (k-i) b s := by
    rw [Finset.sum_eq_single_of_mem i hi]
    · simp
    · intro j _ hj
      simp [coeff_X_pow,hj]
  rw [E]

theorem QuotaAdmissibleCut.lift {k b : ℕ} {s : ℚ} (hs : QuotaAdmissibleCut k b s) (a c : ℕ) :
    QuotaAdmissibleCut (k+a) (b+c) s := by
  induction hs with
  | zero => exact .zero _ _
  | one => exact .one _ _
  | @left k b s h ih =>
    rw [show k+1+a=k+a+1 by omega,show b+1+c=b+c+1 by omega]
    exact .left (by simpa only [show b+1+c=b+c+1 by omega] using ih)
  | @right k b s h ih =>
    rw [show k+1+a=k+a+1 by omega,show b+1+c=b+c+1 by omega]
    exact .right (by simpa only [show k+1+a=k+a+1 by omega] using ih)

#print axioms atomicQuotaMass_eq_at_admissible
#print axioms atomicQuotaMass_X_pow_mul

end HTTrees.ForestAnalytic
