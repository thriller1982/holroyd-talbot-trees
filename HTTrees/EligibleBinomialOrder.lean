module

public import HTTrees.EligibleLikelihoodOrder
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

namespace HTTrees

/-- Cross-multiplied decrease of consecutive binomial ratios, including
the vanishing top coefficient. -/
theorem choose_successor_ratio_antitone (n a b : ℕ) (hab : a≤b) :
    (n.choose (b+1) : ℚ)*(n.choose a : ℚ)≤(n.choose b : ℚ)*(n.choose (a+1) : ℚ) := by
  by_cases hb : b≤n
  · have ha : a≤n := hab.trans hb
    let A : ℚ := n.choose a
    let B : ℚ := n.choose b
    let A' : ℚ := n.choose (a+1)
    let B' : ℚ := n.choose (b+1)
    have E₁ : A'*((a:ℚ)+1)=A*((n:ℚ)-a) := by
      have E := congrArg (fun x : ℕ => (x : ℚ)) (Nat.choose_succ_right_eq n a)
      simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_sub ha,Nat.cast_one] using E
    have E₂ : B'*((b:ℚ)+1)=B*((n:ℚ)-b) := by
      have E := congrArg (fun x : ℕ => (x : ℚ)) (Nat.choose_succ_right_eq n b)
      simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_sub hb,Nat.cast_one] using E
    have H : ((n:ℚ)-b)*((a:ℚ)+1)≤((n:ℚ)-a)*((b:ℚ)+1) := by
      have M : (a:ℚ)≤b := by exact_mod_cast hab
      nlinarith only [mul_nonneg (sub_nonneg.mpr M) (show (0:ℚ)≤(n:ℚ)+1 by positivity)]
    change B'*A≤B*A'
    apply (mul_le_mul_iff_right₀ (show 0<((a:ℚ)+1)*((b:ℚ)+1) by positivity)).mp
    calc
      _ = (B'*((b:ℚ)+1))*A*((a:ℚ)+1) := by ring
      _ = (A*B)*(((n:ℚ)-b)*((a:ℚ)+1)) := by rw [E₂]; ring
      _ ≤ (A*B)*(((n:ℚ)-a)*((b:ℚ)+1)) := mul_le_mul_of_nonneg_left H (by positivity)
      _ = (((a:ℚ)+1)*((b:ℚ)+1))*(B*A') := by
        calc
          _ = B*(A*((n:ℚ)-a))*((b:ℚ)+1) := by ring
          _ = _ := by rw [← E₁]; ring
  · have B : n<b+1 := by omega
    rw [Nat.choose_eq_zero_of_lt B,Nat.cast_zero,zero_mul]
    positivity

def eligibleCountWeight (b c s i : ℕ) : ℚ :=
    if 0<i ∧ i≤s then (b.choose i : ℚ)*(c.choose (s-i) : ℚ) else 0

def eligibleCountShift (b c s i : ℕ) : ℚ :=
    if i=0 then 0 else eligibleCountWeight b c s (i-1)

theorem eligibleCountWeight_nonneg (b c s i : ℕ) : 0≤eligibleCountWeight b c s i := by
  unfold eligibleCountWeight
  split <;> positivity

theorem eligibleCountShift_nonneg (b c s i : ℕ) : 0≤eligibleCountShift b c s i := by
  unfold eligibleCountShift
  split
  · exact le_rfl
  · exact eligibleCountWeight_nonneg _ _ _ _

theorem eligible_count_mlr_upper (b c s : ℕ) {i j : ℕ} (hij : i<j) :
    eligibleCountWeight b c (s+1) i*eligibleCountWeight b c s j≤
      eligibleCountWeight b c s i*eligibleCountWeight b c (s+1) j := by
  by_cases hI : 0<i ∧ i≤s+1
  · by_cases hJ : 0<j ∧ j≤s
    · have hI' : 0<i ∧ i≤s := ⟨hI.1,by omega⟩
      have hJ' : 0<j ∧ j≤s+1 := ⟨hJ.1,by omega⟩
      unfold eligibleCountWeight
      rw [if_pos hI,if_pos hJ,if_pos hI',if_pos hJ',
        show s+1-i=(s-i)+1 by omega,show s+1-j=(s-j)+1 by omega]
      have K := choose_successor_ratio_antitone c (s-j) (s-i) (by omega)
      have W := mul_le_mul_of_nonneg_left K (show 0≤(b.choose i : ℚ)*(b.choose j : ℚ) by positivity)
      linarith only [W]
    · have E : eligibleCountWeight b c s j=0 := if_neg hJ
      rw [E,mul_zero]
      exact mul_nonneg (eligibleCountWeight_nonneg ..) (eligibleCountWeight_nonneg ..)
  · have E : eligibleCountWeight b c (s+1) i=0 := if_neg hI
    rw [E,zero_mul]
    exact mul_nonneg (eligibleCountWeight_nonneg ..) (eligibleCountWeight_nonneg ..)

theorem eligible_count_mlr_shift_lower (b c s : ℕ) {i j : ℕ} (hij : i<j) :
    eligibleCountShift b c s i*eligibleCountWeight b c (s+1) j≤
      eligibleCountWeight b c (s+1) i*eligibleCountShift b c s j := by
  by_cases hI : 0<i-1 ∧ i-1≤s
  · by_cases hJ : 0<j ∧ j≤s+1
    · have i0 : i≠0 := by omega
      have j0 : j≠0 := by omega
      have hI' : 0<i ∧ i≤s+1 := by omega
      have hJ' : 0<j-1 ∧ j-1≤s := by omega
      unfold eligibleCountShift eligibleCountWeight
      rw [if_neg i0,if_neg j0,if_pos hI,if_pos hJ,if_pos hI',if_pos hJ',
        show s-(i-1)=s+1-i by omega,show s-(j-1)=s+1-j by omega]
      have K := choose_successor_ratio_antitone b (i-1) (j-1) (by omega)
      rw [show i-1+1=i by omega,show j-1+1=j by omega] at K
      have W := mul_le_mul_of_nonneg_left K
        (show 0≤(c.choose (s+1-i) : ℚ)*(c.choose (s+1-j) : ℚ) by positivity)
      linarith only [W]
    · have E : eligibleCountWeight b c (s+1) j=0 := if_neg hJ
      rw [E,mul_zero]
      exact mul_nonneg (eligibleCountWeight_nonneg ..) (eligibleCountShift_nonneg ..)
  · have E : eligibleCountShift b c s i=0 := by
      unfold eligibleCountShift
      split
      · rfl
      · exact if_neg hI
    rw [E,zero_mul]
    exact mul_nonneg (eligibleCountWeight_nonneg ..) (eligibleCountShift_nonneg ..)

#print axioms eligible_count_mlr_upper
#print axioms eligible_count_mlr_shift_lower

end HTTrees
