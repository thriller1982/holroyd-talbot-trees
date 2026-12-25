module

public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section

namespace HTTrees

def fallingRatio (k s i : ℕ) : ℚ := (k.descFactorial i : ℚ) / (s.descFactorial i : ℚ)

theorem fallingRatio_nonnegative (k s i : ℕ) : 0 ≤ fallingRatio k s i :=
  div_nonneg (by positivity) (by positivity)

theorem fallingRatio_succ {k s i : ℕ} (hi : i < s) :
    fallingRatio k s (i+1) = ((k-i : ℕ) : ℚ) / ((s-i : ℕ) : ℚ) * fallingRatio k s i := by
  unfold fallingRatio
  rw [Nat.descFactorial_succ,Nat.descFactorial_succ,Nat.cast_mul,Nat.cast_mul]
  rw [mul_div_mul_comm]

/-- Every factor after the first is at most the initial ratio.
The numerator may hit zero before the denominator. -/
theorem fallingRatio_le_pow {k s i : ℕ} (hks : k ≤ s) (hi : i ≤ s) :
    fallingRatio k s i ≤ ((k : ℚ)/s)^i := by
  induction i with
  | zero => simp [fallingRatio]
  | succ i ih =>
    have hpos : i < s := by omega
    rw [fallingRatio_succ hpos,pow_succ']
    apply mul_le_mul ?_ (ih hpos.le) (fallingRatio_nonnegative _ _ _) (by positivity)
    by_cases hk : i ≤ k
    · have h₁ : 0 < (s : ℚ) := by exact_mod_cast (show 0 < s by omega)
      have h₂ : 0 < ((s-i : ℕ) : ℚ) := by exact_mod_cast (show 0 < s-i by omega)
      apply (div_le_div_iff₀ h₂ h₁).mpr
      rw [Nat.cast_sub hk,Nat.cast_sub hpos.le]
      have hki : (k : ℚ) ≤ s := by exact_mod_cast hks
      have H := mul_le_mul_of_nonneg_right hki (show 0 ≤ (i : ℚ) by positivity)
      linarith
    · rw [Nat.sub_eq_zero_of_le (by omega : k ≤ i),Nat.cast_zero,zero_div]
      positivity

/-- Transposition of the two removed dimensions in the falling-factorial
ratio gives the near-boundary estimate used in Section 9. -/
theorem fallingRatio_sub_transpose {s d i : ℕ} (h : d+i ≤ s) :
    fallingRatio (s-d) s i = fallingRatio (s-i) s d := by
  have hd : d ≤ s := by omega
  have hi : i ≤ s := by omega
  have hdi : i ≤ s-d := by omega
  have hid : d ≤ s-i := by omega
  unfold fallingRatio
  have h1 := Nat.factorial_mul_descFactorial hdi
  have h2 := Nat.factorial_mul_descFactorial hid
  have h3 := Nat.factorial_mul_descFactorial hi
  have h4 := Nat.factorial_mul_descFactorial hd
  have he : s-d-i = s-i-d := by omega
  have H := congrArg (fun x : ℕ => (x : ℚ)) h1
  have H' := congrArg (fun x : ℕ => (x : ℚ)) h2
  have H3 := congrArg (fun x : ℕ => (x : ℚ)) h3
  have H4 := congrArg (fun x : ℕ => (x : ℚ)) h4
  simp only [Nat.cast_mul] at H H' H3 H4
  have hf : 0 < ((s-i-d).factorial : ℚ) := by exact_mod_cast Nat.factorial_pos _
  have g1 : 0 < (s.descFactorial i : ℚ) := by
    exact_mod_cast Nat.pos_of_ne_zero (fun e => (not_lt_of_ge hi) (Nat.descFactorial_eq_zero_iff_lt.mp e))
  have g2 : 0 < (s.descFactorial d : ℚ) := by
    exact_mod_cast Nat.pos_of_ne_zero (fun e => (not_lt_of_ge hd) (Nat.descFactorial_eq_zero_iff_lt.mp e))
  apply (div_eq_div_iff g1.ne' g2.ne').mpr
  apply mul_left_cancel₀ hf.ne'
  rw [he] at H
  calc
    _ = ((s-i-d).factorial : ℚ) * ((s-d).descFactorial i : ℚ) * (s.descFactorial d : ℚ) := by ring
    _ = (s.factorial : ℚ) := by rw [H,H4]
    _ = ((s-i-d).factorial : ℚ) * ((s-i).descFactorial d : ℚ) * (s.descFactorial i : ℚ) := by rw [H',H3]
    _ = _ := by ring

#print axioms fallingRatio_le_pow
#print axioms fallingRatio_sub_transpose

end HTTrees
