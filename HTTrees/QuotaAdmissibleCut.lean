module

public import HTTrees.QuotaCutCard
public import HTTrees.ShiftedQuotaWeights

@[expose] public section

namespace HTTrees.ForestAnalytic

open PowerSeries
open scoped PowerSeries

/-- A dyadic cut whose interior branches only use steps at which both
specified quotas are still available. Endpoints stop the recursion. -/
inductive QuotaAdmissibleCut : ℕ → ℕ → ℚ → Prop
  | zero (k b : ℕ) : QuotaAdmissibleCut k b 0
  | one (k b : ℕ) : QuotaAdmissibleCut k b 1
  | left {k b : ℕ} {s : ℚ} : QuotaAdmissibleCut k (b+1) s → QuotaAdmissibleCut (k+1) (b+1) (s/2)
  | right {k b : ℕ} {s : ℚ} : QuotaAdmissibleCut (k+1) b s → QuotaAdmissibleCut (k+1) (b+1) ((1+s)/2)

theorem QuotaAdmissibleCut.bounds {k b : ℕ} {s : ℚ} (h : QuotaAdmissibleCut k b s) :
    0≤s ∧ s≤1 := by
  induction h with
  | zero => norm_num
  | one => norm_num
  | left _ ih => constructor <;> linarith [ih.1,ih.2]
  | right _ ih => constructor <;> linarith [ih.1,ih.2]

theorem QuotaAdmissibleCut.compl {k b : ℕ} {s : ℚ} (h : QuotaAdmissibleCut k b s) :
    QuotaAdmissibleCut b k (1-s) := by
  induction h with
  | zero k b => simpa using QuotaAdmissibleCut.one b k
  | one k b => simpa using QuotaAdmissibleCut.zero b k
  | @left k b s h ih =>
    rw [show 1-s/2=(1+(1-s))/2 by ring]
    exact .right ih
  | @right k b s h ih =>
    rw [show 1-(1+s)/2=(1-s)/2 by ring]
    exact .left ih

theorem quotaDyadic_refine {m n t : ℕ} (hmn : m≤n) :
    (t : ℚ)/2^m=((t*2^(n-m) : ℕ) : ℚ)/2^n := by
  push_cast
  rw [← show m+(n-m)=n by omega,pow_add]
  field_simp
  rw [Nat.add_sub_cancel_left]

theorem QuotaAdmissibleCut.dyadic {k b : ℕ} {s : ℚ} (h : QuotaAdmissibleCut k b s) :
    ∃ t : ℕ,t≤2^(k+b) ∧ s=(t : ℚ)/2^(k+b) := by
  induction h with
  | zero k b => exact ⟨0,Nat.zero_le _,by simp⟩
  | one k b => exact ⟨2^(k+b),le_rfl,by push_cast; field_simp⟩
  | @left k b s h ih =>
    obtain ⟨t,ht,hs⟩ := ih
    refine ⟨t,?_,?_⟩
    · rw [show k+1+(b+1)=(k+(b+1))+1 by omega,pow_succ]
      omega
    · rw [hs,show k+1+(b+1)=(k+(b+1))+1 by omega,pow_succ]
      ring
  | @right k b s h ih =>
    obtain ⟨t,ht,hs⟩ := ih
    refine ⟨2^(k+1+b)+t,?_,?_⟩
    · rw [show k+1+(b+1)=(k+1+b)+1 by omega,pow_succ]
      omega
    · rw [hs,show k+1+(b+1)=(k+1+b)+1 by omega,pow_succ]
      push_cast
      field_simp

theorem exists_quotaAdmissibleCut_of_count {k b u : ℕ} (hu : u≤(k+b).choose k) :
    ∃ s, QuotaAdmissibleCut k b s ∧ quotaPrefixMass 1 k b s=(u : ℚ) := by
  induction n : k+b using Nat.strong_induction_on generalizing k b u with
  | ind n ih =>
    by_cases h0 : u=0
    · exact ⟨0,.zero k b,by rw [quotaPrefixMass_at_zero,h0,Nat.cast_zero]⟩
    by_cases h1 : u=(k+b).choose k
    · exact ⟨1,.one k b,by rw [quotaPrefixMass_at_one,quotaWeight,phi_one,h1]⟩
    cases k with
    | zero => simp at hu h1; omega
    | succ k =>
      cases b with
      | zero => simp at hu h1; omega
      | succ b =>
        have Hchoose : (k+1+(b+1)).choose (k+1) =
            (k+(b+1)).choose k+(k+1+b).choose (k+1) := by
          rw [show k+1+(b+1)=(k+(b+1))+1 by omega,Nat.choose_succ_succ,
            show k+1+b=k+(b+1) by omega]
        by_cases hl : u≤(k+(b+1)).choose k
        · obtain ⟨s,hs,hq⟩ := ih (k+(b+1)) (by omega) hl rfl
          exact ⟨s/2,.left hs,(quotaPrefixMass_left_rescale 1 k b hs.bounds.2).trans hq⟩
        · have hh : u-(k+(b+1)).choose k ≤ (k+1+b).choose (k+1) := by omega
          obtain ⟨s,hs,hq⟩ := ih (k+1+b) (by omega) hh rfl
          refine ⟨(1+s)/2,.right hs,?_⟩
          rw [quotaPrefixMass_right_rescale 1 k b hs.bounds.1,hq,quotaWeight,phi_one,
            Nat.cast_sub (by omega : (k+(b+1)).choose k≤u)]
          ring

/-- On an admissible cut, a law with extra reserved quotas is determined
by matching all the uncut branch weights before the base quotas stop. -/
theorem QuotaAdmissibleCut.mass_transport {k b a c : ℕ} {s : ℚ}
    (hs : QuotaAdmissibleCut k b s) (H G : ℚ⟦X⟧)
    (hw : ∀ i≤k,∀ j≤b, quotaWeight H (i+a) (j+c)=quotaWeight G i j) :
    quotaPrefixMass H (k+a) (b+c) s=quotaPrefixMass G k b s := by
  induction hs with
  | zero => rw [quotaPrefixMass_at_zero,quotaPrefixMass_at_zero]
  | one k b => rw [quotaPrefixMass_at_one,quotaPrefixMass_at_one,hw k le_rfl b le_rfl]
  | @left k b t hs ih =>
    have Hsmall := ih (fun i hi j hj => hw i (by omega) j hj)
    rw [show k+1+a=k+a+1 by omega,show b+1+c=b+c+1 by omega,
      quotaPrefixMass_left_rescale _ _ _ hs.bounds.2,
      quotaPrefixMass_left_rescale _ _ _ hs.bounds.2,show b+c+1=b+1+c by omega,Hsmall]
  | @right k b t hs ih =>
    have Hsmall := ih (fun i hi j hj => hw i hi j (by omega))
    rw [show k+1+a=k+a+1 by omega,show b+1+c=b+c+1 by omega,
      quotaPrefixMass_right_rescale _ _ _ hs.bounds.1,
      quotaPrefixMass_right_rescale _ _ _ hs.bounds.1,
      show b+c+1=b+1+c by omega,hw k (by omega) (b+1) le_rfl,
      show k+a+1=k+1+a by omega,Hsmall]

/-- At admissible cuts the law with forced terminal successes agrees
with the law at the common smaller quotas but with the original
sampling depth. -/
theorem QuotaAdmissibleCut.mass_monomial_transport {k b : ℕ} {s : ℚ}
    (hs : QuotaAdmissibleCut k b s) (a c : ℕ) :
    quotaPrefixMass (X^a) (k+a) (b+c) s=quotaPrefixMass ((geom 1)^c) k b s := by
  apply hs.mass_transport
  intro i hi j hj
  have HL : quotaWeight (X^a) (i+a) (j+c)=quotaWeight 1 i (j+c) := by
    unfold quotaWeight
    have H := phi_X_pow_mul i (i+(j+c)) a 1
    rw [mul_one,show i+(j+c)+a=i+a+(j+c) by omega] at H
    exact H
  have HR := quotaWeight_add_depth (H:=(geom 1)^c) i j c
  rw [← mul_pow,q_mul_geom,one_pow] at HR
  exact HL.trans HR

#print axioms exists_quotaAdmissibleCut_of_count
#print axioms QuotaAdmissibleCut.mass_monomial_transport

end HTTrees.ForestAnalytic
