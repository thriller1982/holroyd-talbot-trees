module

public import HTTrees.C1ScalarPrepared

@[expose] public section

namespace HTTrees.ForestAnalytic

theorem c1Bisect_eq_of_adjacent {K M D ε step : ℚ}
    (hD : 0≤D) (hM : D/8<M) (hε : 0≤ε) (hs : 0<step)
    {i : ℕ} (hi : 0 < i)
    (hlTest : c1MomentTest M D ε (((i-1:ℕ):ℚ)*step) ≤ K)
    (hhTest : K < c1MomentTest M D ε ((i:ℚ)*step)) (n a : ℕ)
    (ha : a < i) (hb : i≤a+2^n) (half : ((a+2^n:ℕ):ℚ)*step≤1/2) :
    c1Bisect K M D ε n ((a:ℚ)*step) (((a+2^n:ℕ):ℚ)*step)=(i:ℚ)*step := by
  induction n generalizing a with
  | zero =>
    have E : a+2^0=i := by simp at hb ⊢; omega
    rw [c1Bisect,E]
  | succ n ih =>
    let m := a+2^n
    have hiN : i≤a+2^n.succ := hb
    have haPow : a+2^n.succ=m+2^n := by dsimp [m]; rw [pow_succ]; omega
    have hm : (m:ℚ)*step = ((a:ℚ)*step+((a+2^n.succ:ℕ):ℚ)*step)/2 := by
      rw [haPow]; dsimp [m]; push_cast; ring
    have U (j : ℕ) (H : j≤a+2^n.succ) : (j:ℚ)*step≤1/2 :=
      (mul_le_mul_of_nonneg_right (by exact_mod_cast H) hs.le).trans half
    have mono {p q : ℕ} (hpq : p≤q) (hq : q≤a+2^n.succ) :
        c1MomentTest M D ε ((p:ℚ)*step)≤c1MomentTest M D ε ((q:ℚ)*step) := by
      rcases lt_or_eq_of_le hpq with pq|rfl
      · exact (c1MomentTest_strict hD hM hε (by positivity)
          (mul_lt_mul_of_pos_right (by exact_mod_cast pq) hs) (U q hq)).le
      · exact le_rfl
    have mU : m≤a+2^n.succ := by rw [haPow]; omega
    rw [c1Bisect,← hm]
    by_cases h : i≤m
    · have htest := hhTest.trans_le (mono h mU)
      rw [if_pos htest]
      exact ih a ha h (U m mU)
    · have cmp := (mono (show m ≤ i-1 by omega) (by omega : i-1≤a+2^n.succ)).trans hlTest
      rw [if_neg (not_lt_of_ge cmp),haPow]
      exact ih m (by omega) (haPow ▸ hb) (haPow ▸ half)

def c1AdjacentStep : ℚ := 1/33554432

def C1FiniteRootToken (r j i z : ℕ) : Prop :=
  0<z ∧ z≤2^24 ∧
  c1MomentTest (2*r-j : ℕ) (2*r-1-i : ℕ) (c1Epsilon (r-j))
    (((z-1:ℕ):ℚ)*c1AdjacentStep)≤(r-j:ℕ) ∧
  ((r-j:ℕ):ℚ)<c1MomentTest (2*r-j : ℕ) (2*r-1-i : ℕ) (c1Epsilon (r-j))
    ((z:ℚ)*c1AdjacentStep)

instance (r j i z : ℕ) : Decidable (C1FiniteRootToken r j i z) := by
  unfold C1FiniteRootToken
  infer_instance

theorem c1FiniteRoot_eq_of_token {r j i z : ℕ} (hr : 62≤r) (hj : j≤2)
    (hd : C1FiniteRootToken r j i z) :
    c1FiniteRoot r j i=(z:ℚ)*c1AdjacentStep := by
  obtain ⟨z0,z1,l,u⟩ := hd
  have P : 0<c1AdjacentStep := by norm_num [c1AdjacentStep]
  have B : (((0+2^24 : ℕ)):ℚ)*c1AdjacentStep=1/2 := by norm_num [c1AdjacentStep]
  have hD : 0≤(((2*r-1-i : ℕ)):ℚ) := by positivity
  have hM : ((2*r-1-i:ℕ):ℚ)/8<((2*r-j:ℕ):ℚ) := by
    have E : ((2*r-1-i:ℕ):ℚ)≤(2:ℚ)*r := by exact_mod_cast (show 2*r-1-i≤2*r by omega)
    have F : 2*(r:ℚ)-2≤((2*r-j:ℕ):ℚ) := by
      have A : (2*r-2 : ℕ)≤2*r-j := by omega
      have B' : (((2*r-2 : ℕ)):ℚ)≤((2*r-j:ℕ):ℚ) := by exact_mod_cast A
      rw [Nat.cast_sub (by omega : 2≤2*r)] at B'
      simpa only [Nat.cast_mul,Nat.cast_ofNat] using B'
    have rr : (62:ℚ)≤r := by exact_mod_cast hr
    linarith only [E,F,rr]
  have hE : 0≤c1Epsilon (r-j) := by
    have T : (2:ℚ)≤(r-j:ℕ) := by exact_mod_cast (show 2≤r-j by omega)
    unfold c1Epsilon
    split
    · norm_num
    · exact div_nonneg (by norm_num) (by linarith)
  have A := c1Bisect_eq_of_adjacent hD hM hE P z0 l u 24 0 (by omega) (by omega) B.le
  unfold c1FiniteRoot
  rwa [B, Nat.cast_zero,zero_mul] at A

theorem c1ReplayRoots_eq_tokenList {r j : ℕ} (hr : 62≤r) (hj : j≤2) (h160 : r ≠ 160)
    (ks : List Nat) (a : Nat) (h : ∀ i : Fin ks.length, C1FiniteRootToken r j (a+i.val) ks[i]) :
    ((List.range' a ks.length).map (c1ReplayRoot r j)) = ks.map (fun k : Nat => (k:ℚ)*c1AdjacentStep) := by
  induction ks generalizing a with
  | nil => rfl
  | cons k ys ih =>
    simp only [List.length_cons,List.range'_succ,List.map_cons]
    have h₀ : C1FiniteRootToken r j a k := h ⟨0,by simp⟩
    have H := c1FiniteRoot_eq_of_token hr hj h₀
    rw [show c1ReplayRoot r j a=(k:ℚ)*c1AdjacentStep by simpa [c1ReplayRoot,h160] using H]
    congr 1
    apply ih
    intro i
    have q := h ⟨i.val+1,by simpa only [List.length_cons,Nat.succ_lt_succ_iff] using i.isLt⟩
    simpa [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using q

#print axioms c1ReplayRoots_eq_tokenList
#print axioms c1Bisect_eq_of_adjacent
#print axioms c1FiniteRoot_eq_of_token
end HTTrees.ForestAnalytic
