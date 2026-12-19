module

public import HTTrees.SpectralJohnsonOperator
public import HTTrees.SpectralDisjointAdjoint
public import HTTrees.SpectralFalling

@[expose] public section

namespace HTTrees

open scoped BigOperators

theorem choose_quotient_fallingRatio {n k i : ℕ} (hi : i≤k) (hk : k≤n) :
    ((n-i).choose (k-i):ℚ)/(n.choose k:ℚ)=fallingRatio k n i := by
  have H := Nat.choose_mul (n:=n) (k:=k) (s:=i) hi
  have D₁ : (n.choose i:ℚ)≠0 := by exact_mod_cast (Nat.choose_pos (hi.trans hk)).ne'
  have D₂ : (n.choose k:ℚ)≠0 := by exact_mod_cast (Nat.choose_pos hk).ne'
  have F : (i.factorial:ℚ)≠0 := by exact_mod_cast (Nat.factorial_ne_zero i)
  unfold fallingRatio
  rw [Nat.descFactorial_eq_factorial_mul_choose,Nat.descFactorial_eq_factorial_mul_choose]
  push_cast
  rw [mul_div_mul_left _ _ F]
  apply (div_eq_div_iff D₂ D₁).mpr
  exact_mod_cast (by simpa only [Nat.mul_comm] using H.symm : (n-i).choose (k-i)*n.choose i=k.choose i*n.choose k)

theorem disjointAverage_harmonic_falling {V : Type*} [DecidableEq V] {U A : Finset V}
    (hA : A⊆U) {i k : ℕ} (hi : i≤k) (hk : k≤U.card-A.card)
    (f : Finset V→ℚ) (hf : SliceHarmonic U i f) :
    disjointAverage U k (liftSlice i f) A=
      (-1:ℚ)^i*fallingRatio k (U.card-A.card) i*liftSlice i f A := by
  rw [disjointAverage_harmonic_lift hA hi hf,mul_div_assoc,choose_quotient_fallingRatio hi hk]

/-- Divide the Johnson count by the number of ordered swaps. -/
theorem johnsonAverage_harmonic {V : Type*} [DecidableEq V] {U A : Finset V}
    (hA : A⊆U) {i : ℕ} (hi : i+1≤A.card) (hproper : A.card<U.card)
    (f : Finset V→ℚ) (hf : SliceHarmonic U (i+1) f) :
    johnsonSum U (liftSlice (i+1) f) A/((A.card:ℚ)*((U.card:ℚ)-A.card))=
      (1-((i+1:ℕ):ℚ)*((U.card:ℚ)-i)/((A.card:ℚ)*((U.card:ℚ)-A.card)))*
        liftSlice (i+1) f A := by
  rw [johnsonSum_harmonic_lift hA hf,Nat.cast_sub hi,Nat.cast_sub (by omega : i≤A.card),
    Nat.cast_sub hproper.le]
  have p : (0:ℚ)<A.card := by exact_mod_cast (show 0<A.card by omega)
  have q : (A.card:ℚ)<U.card := by exact_mod_cast hproper
  field_simp
  push_cast
  ring

/-- The Johnson correction used for the rectangular operator acts
on a single harmonic lift by the advertised affine multiplier. -/
theorem johnson_correction_harmonic {V : Type*} [DecidableEq V] {U A : Finset V}
    (hA : A⊆U) {i : ℕ} (hi : i+1≤A.card) (hproper : A.card<U.card)
    (f : Finset V→ℚ) (hf : SliceHarmonic U (i+1) f) (c : ℚ) :
    let F := liftSlice (i+1) f
    let m : ℚ := U.card
    let k : ℚ := A.card
    let R := johnsonSum U F A/(k*(m-k))
    F A-(c*k*(m-k)/m)*(F A-R)=
      (1-c*((i+1:ℕ):ℚ)*(m-i)/m)*F A := by
  intro F m k R
  have E := johnsonAverage_harmonic hA hi hproper f hf
  change R=(1-((i+1:ℕ):ℚ)*(m-i)/(k*(m-k)))*F A at E
  rw [E]
  have p : 0<k := by dsimp [k]; exact_mod_cast (show 0<A.card by omega)
  have q : k<m := by dsimp [k,m]; exact_mod_cast hproper
  have M : 0<m := p.trans q
  have D : m-k≠0 := sub_ne_zero.mpr q.ne'
  field_simp [p.ne',M.ne',D]
  ring

#print axioms johnson_correction_harmonic

#print axioms disjointAverage_harmonic_falling
#print axioms johnsonAverage_harmonic

end HTTrees
