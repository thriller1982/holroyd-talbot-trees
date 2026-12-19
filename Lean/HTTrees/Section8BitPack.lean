module

public import HTTrees.Section8Compressed
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

namespace HTTrees.Section8

open scoped BigOperators

/-- A fixed-width little-endian array of unsigned digits. -/
def packNat (bits : ℕ) : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | n+1, f => 2^bits * packNat bits n (fun i => f (i+1)) + f 0

def packInt (bits n : ℕ) (f : ℕ → Int) : Int :=
  ∑ i ∈ Finset.range n, f i * (2:Int)^(bits*i)

theorem packNat_coe (bits n : ℕ) (f : ℕ → ℕ) :
    (packNat bits n f : Int) = packInt bits n (fun i => (f i : Int)) := by
  induction n generalizing f with
  | zero => simp [packNat,packInt]
  | succ n ih =>
    rw [packNat,packInt,Finset.sum_range_succ']
    push_cast
    rw [ih,packInt,Finset.mul_sum]
    simp only [Nat.mul_zero,pow_zero,mul_one]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    rw [Nat.mul_succ]
    ring

theorem packInt_add (bits n : ℕ) (f g : ℕ → Int) :
    packInt bits n (fun i => f i+g i)=packInt bits n f+packInt bits n g := by
  simp only [packInt,add_mul,Finset.sum_add_distrib]

theorem packInt_mul (bits n : ℕ) (c : Int) (f : ℕ → Int) :
    packInt bits n (fun i => c*f i)=c*packInt bits n f := by
  simp only [packInt,Finset.mul_sum,mul_assoc]

theorem packInt_sum {J : Type*} (bits n : ℕ) (S : Finset J) (f : J → ℕ → Int) :
    packInt bits n (fun i => ∑ j ∈ S, f j i)=∑ j ∈ S, packInt bits n (f j) := by
  simp only [packInt,Finset.sum_mul]
  exact Finset.sum_comm

/-- With no digit overflow, the test bit at each lane boundary reads
just that digit's most significant bit. -/
theorem packNat_testBit (k n : ℕ) (f : ℕ → ℕ)
    (bound : ∀ i<n, f i<2^(k+1)) {i : ℕ} (hi : i<n) :
    (packNat (k+1) n f).testBit ((k+1)*i+k) = (f i).testBit k := by
  induction n generalizing i f with
  | zero => omega
  | succ n ih =>
    rw [packNat,Nat.testBit_two_pow_mul_add _ (bound 0 (by omega))]
    cases i with
    | zero => simp
    | succ i =>
      have A : ¬(k+1)*(i+1)+k<k+1 := by rw [Nat.mul_succ]; omega
      have B : (k+1)*(i+1)+k-(k+1) = (k+1)*i+k := by rw [Nat.mul_succ]; omega
      rw [ite_eq_right A,B]
      exact ih (fun i => f (i+1)) (fun j hj => bound (j+1) (by omega)) (by omega)

theorem topBit_iff (k x : ℕ) (hx : x<2^(k+1)) :
    x.testBit k=true ↔ 2^k≤x := by
  constructor
  · intro h
    by_contra hb
    rw [Nat.testBit_lt_two_pow (by omega)] at h
    contradiction
  · intro h
    exact Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt h hx

def laneMask (k n : ℕ) : ℕ := packNat (k+1) n (fun _ => 2^k)

/-- One bitwise operation tests the sign of every adjusted slack. Bounds
exclude carries and are hypotheses of the verified checker, not trusted. -/
theorem signed_pack_nonneg (k n : ℕ) (slack : ℕ → Int)
    (lo : ∀ i<n, -(2:Int)^k≤slack i)
    (hi : ∀ i<n, slack i<(2:Int)^k)
    (P : Int) (hP : P = packInt (k+1) n (fun i => (2:Int)^k+slack i))
    (ok : P.toNat &&& laneMask k n = laneMask k n) :
    ∀ i<n, 0≤slack i := by
  let f (i : ℕ) := ((2:Int)^k+slack i).toNat
  have E (i : ℕ) (hi' : i<n) : (f i:Int)=(2:Int)^k+slack i :=
    Int.toNat_of_nonneg (by have := lo i hi'; omega)
  have bf (i : ℕ) (hi' : i<n) : f i<2^(k+1) := by
    have H := hi i hi'
    have G : (f i:Int)<(2:Int)^(k+1) := by rw [E i hi',pow_succ]; omega
    exact_mod_cast G
  have PE : (packNat (k+1) n f : Int)=P := by
    rw [packNat_coe,hP,packInt,packInt]
    apply Finset.sum_congr rfl
    intro i hi
    rw [E i (Finset.mem_range.mp hi)]
  intro i hi'
  have M : (laneMask k n).testBit ((k+1)*i+k)=true := by
    rw [laneMask,packNat_testBit _ _ _ (by intros; rw [pow_succ]; have := Nat.two_pow_pos k; omega) hi']
    exact Nat.testBit_two_pow_self
  have S := congrArg (fun x : ℕ => x.testBit ((k+1)*i+k)) ok
  rw [Nat.testBit_and,M,Bool.and_true,← PE,Int.toNat_natCast,packNat_testBit _ _ _ bf hi'] at S
  have H := (topBit_iff k (f i) (bf i hi')).mp S
  have H' : (2:Int)^k≤(f i:Int) := by exact_mod_cast H
  rw [E i hi'] at H'
  omega

#print axioms signed_pack_nonneg
#print axioms packNat_coe


theorem laneMask_coe (k n : ℕ) :
    (laneMask k n:Int)=packInt (k+1) n (fun _ => (2:Int)^k) := by
  unfold laneMask
  rw [packNat_coe]
  push_cast
  rfl

theorem packed_linear_slack (k n : ℕ) {J : Type*} [Fintype J] (a : J→ℕ→Int) (c : J→Int) :
    (laneMask k n:Int) + (∑ j, c j * packInt (k+1) n (a j)) =
      packInt (k+1) n (fun i => (2:Int)^k + ∑ j, c j*a j i) := by
  rw [packInt_add,laneMask_coe, packInt_sum]
  simp only [packInt_mul]

theorem signed_sum_bounds {J : Type*} (S : Finset J) (B : Int) (f : J→Int)
    (H : ∀ j ∈ S, -B≤f j ∧ f j≤B) :
    -(S.card:Int)*B≤∑ j ∈ S,f j ∧ (∑ j ∈ S,f j)≤(S.card:Int)*B := by
  have H0 := Finset.sum_le_sum (fun j hj => (H j hj).1)
  have H1 := Finset.sum_le_sum (fun j hj => (H j hj).2)
  simpa only [Finset.sum_const,nsmul_eq_mul,neg_mul,mul_neg] using And.intro H0 H1

end HTTrees.Section8
