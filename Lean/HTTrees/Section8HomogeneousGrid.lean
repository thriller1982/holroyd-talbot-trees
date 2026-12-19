module

public import HTTrees.Section8Homogeneous

@[expose] public section

namespace HTTrees.Section8

open scoped BigOperators

/-- Monomials in two homogeneous coordinates, indexed by the second exponent. -/
def homogeneousWeight (k : ℕ) (x y : ℚ) (i : ℕ) : ℚ := x^(k-i)*y^i

def homogeneousSum (k : ℕ) (x y : ℚ) (f : ℕ → ℚ) : ℚ :=
  ∑ i ∈ Finset.range (k+1), f i * homogeneousWeight k x y i

theorem homogeneousSum_shift0 (k : ℕ) (x y : ℚ) (f : ℕ → ℚ) :
    homogeneousSum (k+1) x y (fun i => if i ≤ k then f i else 0) =
      x * homogeneousSum k x y f := by
  rw [homogeneousSum, Finset.sum_range_succ, homogeneousSum, Finset.mul_sum]
  simp only [Nat.not_succ_le_self, ite_false, zero_mul, add_zero]
  apply Finset.sum_congr rfl
  intro i hi
  have H := Finset.mem_range.mp hi
  rw [ite_eq_left (by omega), homogeneousWeight, homogeneousWeight,
    show k+1-i=k-i+1 by omega, pow_succ]
  ring

theorem homogeneousSum_shift1 (k : ℕ) (x y : ℚ) (f : ℕ → ℚ) :
    homogeneousSum (k+1) x y (fun i => if i = 0 then 0 else f (i-1)) =
      y * homogeneousSum k x y f := by
  rw [homogeneousSum, Finset.sum_range_succ', homogeneousSum, Finset.mul_sum]
  simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel,
    ite_true, zero_mul, add_zero]
  apply Finset.sum_congr rfl
  intro i hi
  rw [homogeneousWeight, homogeneousWeight,
    show k+1-(i+1)=k-i by omega, pow_succ]
  ring

theorem homogeneousSum_add (k : ℕ) (x y : ℚ) (f g : ℕ → ℚ) :
    homogeneousSum k x y (fun i => f i + g i) =
      homogeneousSum k x y f + homogeneousSum k x y g := by
  simp only [homogeneousSum, add_mul, Finset.sum_add_distrib]

theorem homogeneousSum_mul (k : ℕ) (x y c : ℚ) (f : ℕ → ℚ) :
    homogeneousSum k x y (fun i => c * f i) = c * homogeneousSum k x y f := by
  simp only [homogeneousSum, Finset.mul_sum, mul_assoc]

theorem homogeneousSum_zero (k : ℕ) (x y : ℚ) :
    homogeneousSum k x y (fun _ => 0) = 0 := by
  simp [homogeneousSum]

#print axioms homogeneousSum_shift0
#print axioms homogeneousSum_shift1


def axisShift (k : ℕ) (s : Bool) (f : ℕ → ℚ) (i : ℕ) : ℚ :=
  if s then (if 1 ≤ i ∧ i-1 ≤ k then f (i-1) else 0) else (if i ≤ k then f i else 0)

theorem homogeneousSum_axisShift (k : ℕ) (s : Bool) (x y : ℚ) (f : ℕ → ℚ) :
    homogeneousSum (k+1) x y (axisShift k s f) =
      (if s then y else x) * homogeneousSum k x y f := by
  cases s
  · exact homogeneousSum_shift0 k x y f
  · calc
      homogeneousSum (k+1) x y (axisShift k true f) =
          homogeneousSum (k+1) x y (fun i => if i = 0 then 0 else f (i-1)) := by
        unfold homogeneousSum
        apply Finset.sum_congr rfl
        intro i hi
        have Hi := Finset.mem_range.mp hi
        have Hk : i-1≤k := by omega
        by_cases H : i=0
        · simp [axisShift,H]
        · have Hpos : 1≤i := by omega
          simp [axisShift,H,Hpos,Hk]
      _ = _ := homogeneousSum_shift1 k x y f

def gridEval (k : ℕ) (x y z t : ℚ) (F : ℕ → ℕ → ℚ) : ℚ :=
  homogeneousSum k x y (fun i => homogeneousSum k z t (F i))

def gridShift (k : ℕ) (s r : Bool) (F : ℕ → ℕ → ℚ) (i j : ℕ) : ℚ :=
  axisShift k s (fun p => axisShift k r (F p) j) i

theorem gridEval_shift (k : ℕ) (s r : Bool) (x y z t : ℚ) (F : ℕ → ℕ → ℚ) :
    gridEval (k+1) x y z t (gridShift k s r F) =
      (if s then y else x) * (if r then t else z) * gridEval k x y z t F := by
  unfold gridEval
  have H (i : ℕ) :
      homogeneousSum (k+1) z t (gridShift k s r F i) =
        axisShift k s (fun p => homogeneousSum (k+1) z t (axisShift k r (F p))) i := by
    change homogeneousSum (k+1) z t
      (fun j => axisShift k s (fun p => axisShift k r (F p) j) i) = _
    cases s
    · by_cases hi : i ≤ k <;> simp only [axisShift,Bool.false_eq_true,ite_false,ite_true,hi,homogeneousSum_zero]; rfl
    · by_cases hi : 1 ≤ i ∧ i-1 ≤ k <;> simp only [axisShift,ite_false,ite_true,hi,true_and,homogeneousSum_zero]; rfl
  simp only [H, homogeneousSum_axisShift, homogeneousSum_mul]
  ring

theorem gridEval_add (k : ℕ) (x y z t : ℚ) (F G : ℕ → ℕ → ℚ) :
    gridEval k x y z t (fun i j => F i j + G i j) =
      gridEval k x y z t F + gridEval k x y z t G := by
  simp only [gridEval,homogeneousSum_add]

theorem gridEval_mul (k : ℕ) (x y z t c : ℚ) (F : ℕ → ℕ → ℚ) :
    gridEval k x y z t (fun i j => c * F i j) = c * gridEval k x y z t F := by
  simp only [gridEval,homogeneousSum_mul]

def gridLinear (k : ℕ) (a b c d : ℚ) (F : ℕ → ℕ → ℚ) (i j : ℕ) : ℚ :=
  a * gridShift k false false F i j + b * gridShift k false true F i j +
    c * gridShift k true false F i j + d * gridShift k true true F i j

theorem gridEval_linear (k : ℕ) (x y z t a b c d : ℚ) (F : ℕ → ℕ → ℚ) :
    gridEval (k+1) x y z t (gridLinear k a b c d F) =
      (a*x*z+b*x*t+c*y*z+d*y*t) * gridEval k x y z t F := by
  unfold gridLinear
  simp only [gridEval_add,gridEval_mul,gridEval_shift,
    Bool.false_eq_true,ite_false,ite_true]
  ring

#print axioms gridEval_linear


def analyticGrid (b h : ℕ) : ℕ → ℕ → ℕ → ℚ
  | 0 => fun i j => if i = 0 ∧ j = 0 then 1 else 0
  | k+1 => gridLinear k
      (factor b h k 0 0) (factor b h k 0 1) (factor b h k 1 0) (factor b h k 1 1)
      (analyticGrid b h k)

theorem gridEval_analyticGrid (b h k : ℕ) (u w : ℚ) :
    gridEval k ((b:ℚ)+1-6*u) (6*u-b) (1-61*w) (61*w) (analyticGrid b h k) =
      ∏ v ∈ Finset.range k, factorValue b h v u w := by
  induction k with
  | zero => simp [gridEval,homogeneousSum,homogeneousWeight,analyticGrid]
  | succ k ih =>
    rw [analyticGrid,gridEval_linear,ih,Finset.prod_range_succ,factorValue]
    ring

def momentGridPrefix (b h k : ℕ) : Array Int :=
  (List.range k).foldl (fun a v => momentStep b h v a)
    (Array.ofFn fun i : Fin 256 => if i = 0 then 1 else 0)

theorem momentGridPrefix_succ (b h k : ℕ) :
    momentGridPrefix b h (k+1) = momentStep b h k (momentGridPrefix b h k) := by
  simp [momentGridPrefix,List.range_succ,List.foldl_append]

theorem momentGridPrefix_size (b h k : ℕ) : (momentGridPrefix b h k).size = 256 := by
  cases k
  · simp [momentGridPrefix]
  · simp [momentGridPrefix_succ,momentStep]

theorem axisShift_eq (k : ℕ) (s : Bool) (f : ℕ → ℚ) (i : ℕ) :
    let p : ℕ := if s then 1 else 0
    axisShift k s f i = if p ≤ i ∧ i-p ≤ k then f (i-p) else 0 := by
  cases s <;> simp [axisShift]

theorem gridShift_eq (k : ℕ) (s r : Bool) (F : ℕ → ℕ → ℚ) (i j : ℕ) :
    let p : ℕ := if s then 1 else 0
    let q : ℕ := if r then 1 else 0
    gridShift k s r F i j =
      if p ≤ i ∧ q ≤ j ∧ i-p ≤ k ∧ j-q ≤ k then F (i-p) (j-q) else 0 := by
  let p : ℕ := if s then 1 else 0
  let q : ℕ := if r then 1 else 0
  change gridShift k s r F i j =
    if p ≤ i ∧ q ≤ j ∧ i-p ≤ k ∧ j-q ≤ k then F (i-p) (j-q) else 0
  unfold gridShift
  have E : axisShift k s (fun a => axisShift k r (F a) j) i =
      if p≤i ∧ i-p≤k then axisShift k r (F (i-p)) j else 0 :=
    axisShift_eq k s _ i
  rw [E]
  by_cases H : p≤i ∧ i-p≤k
  · rw [ite_eq_left H]
    have E' : axisShift k r (F (i-p)) j =
        if q≤j ∧ j-q≤k then F (i-p) (j-q) else 0 :=
      axisShift_eq k r _ j
    rw [E']
    by_cases J : q≤j ∧ j-q≤k
    · rw [ite_eq_left J,ite_eq_left (by tauto)]
    · rw [ite_eq_right J,ite_eq_right (by tauto)]
  · rw [ite_eq_right H,ite_eq_right (by tauto)]

theorem analyticGrid_step (b h k i j : ℕ) :
    analyticGrid b h (k+1) i j =
      (∑ p ∈ Finset.range 2, ∑ q ∈ Finset.range 2,
        if p ≤ i ∧ q ≤ j ∧ i-p ≤ k ∧ j-q ≤ k
        then (factor b h k p q : ℚ)*analyticGrid b h k (i-p) (j-q)
        else 0) := by
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add]
  simp only [analyticGrid,gridLinear,gridShift_eq,Bool.false_eq_true,
    ite_false,ite_true,Nat.zero_le,Nat.sub_zero,true_and, mul_ite, mul_zero,
    add_assoc]

theorem analyticGrid_support (b h k i j : ℕ) (H : k<i ∨ k<j) :
    analyticGrid b h k i j = 0 := by
  cases k with
  | zero =>
    simp only [analyticGrid]
    split <;> simp_all
  | succ k =>
    rw [analyticGrid_step]
    apply Finset.sum_eq_zero
    intro p hp
    apply Finset.sum_eq_zero
    intro q hq
    have hp' := Finset.mem_range.mp hp
    have hq' := Finset.mem_range.mp hq
    rw [ite_eq_right (by omega)]

#print axioms gridEval_analyticGrid


theorem momentGridPrefix_step_get (b h k i j : ℕ) (hi : i < 16) (hj : j < 16) :
    (momentGridPrefix b h (k+1))[(16*i+j)]?.getD 0 =
      ∑ p ∈ Finset.range 2, ∑ q ∈ Finset.range 2,
        if p ≤ i ∧ q ≤ j
        then factor b h k p q * (momentGridPrefix b h k)[16*(i-p)+(j-q)]?.getD 0
        else 0 := by
  have H : 16*i+j < 256 := by omega
  have Hd : (i*16+j)/16 = i := by omega
  have Hm : (i*16+j)%16 = j := by omega
  rw [momentGridPrefix_succ,momentStep,Array.getElem?_ofFn,dite_eq_left H]
  simp only [Option.getD_some,Hd,Hm,Finset.sum_range_succ,Finset.sum_range_zero,
    zero_add,Bool.and_eq_true,decide_eq_true_eq,mul_comm (a := 16),add_assoc]

theorem momentGridPrefix_agrees (b h k i j : ℕ) (hi : i<16) (hj : j<16) :
    ((momentGridPrefix b h k)[16*i+j]?.getD 0 : ℚ) = analyticGrid b h k i j := by
  induction k generalizing i j with
  | zero =>
    have H : 16*i+j < 256 := by omega
    rw [momentGridPrefix, List.range_zero, List.foldl_nil, Array.getElem?_ofFn, dite_eq_left H]
    simp only [analyticGrid, Option.getD_some,Fin.ext_iff,Fin.val_zero]
    by_cases I : i=0 <;> by_cases J : j=0 <;> simp [I,J]
  | succ k ih =>
    rw [momentGridPrefix_step_get b h k i j hi hj, analyticGrid_step]
    push_cast
    apply Finset.sum_congr rfl
    intro p hp
    apply Finset.sum_congr rfl
    intro q hq
    have H := ih (i-p) (j-q) (by omega) (by omega)
    rw [H]
    by_cases Hp : p≤i ∧ q≤j
    · by_cases HK : i-p ≤ k ∧ j-q ≤ k
      · simp [Hp.1,Hp.2,HK.1,HK.2]
      · have Z := analyticGrid_support b h k (i-p) (j-q) (by omega)
        simp [Hp,Z]
    · have H' : ¬(p ≤ i ∧ q ≤ j ∧ i - p ≤ k ∧ j - q ≤ k) := by tauto
      rw [ite_eq_right Hp, ite_eq_right H']

#print axioms momentGridPrefix_agrees

end HTTrees.Section8
