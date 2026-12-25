module

public import HTTrees.AtomicSingleVertexTemplate
public import HTTrees.TemplateFirstRowAffine

@[expose] public section

namespace HTTrees.ForestAnalytic

open PowerSeries
open scoped PowerSeries

private theorem choose_pair_weight (i j : ℕ) :
    (((i+j).choose i : ℕ) : ℚ)*((i : ℚ)+j+2)*((i : ℚ)+j+1) =
      (((i+j+2).choose (i+1) : ℕ) : ℚ)*((i : ℚ)+1)*((j : ℚ)+1) := by
  have E₀ : ((i : ℚ)+j+1)*((i+j).choose i : ℚ) = ((i+j+1).choose (i+1) : ℚ)*(i+1) := by
    exact_mod_cast Nat.add_one_mul_choose_eq (i+j) i
  have E₁ : ((i+j+1).choose (i+1) : ℚ)*((i : ℚ)+j+2) =
      ((i+j+2).choose (i+1) : ℚ)*(j+1) := by
    have H := Nat.choose_mul_succ_eq (i+j+1) (i+1)
    rw [show i+j+1+1-(i+1)=j+1 by omega] at H
    exact_mod_cast H
  linear_combination ((i : ℚ)+j+2)*E₀ + ((i : ℚ)+1)*E₁

private theorem choose_pair_le (i j : ℕ) (h : i<j) (hj : 2≤ j) :
    ((i+j).choose i : ℚ) ≤ (3/10)*((i+j+2).choose (i+1) : ℚ) := by
  have P : 0<((i : ℚ)+j+2)*((i : ℚ)+j+1) := by positivity
  have hi : (0 : ℚ) ≤ i := by positivity
  have hj' : (2 : ℚ)≤ j := by exact_mod_cast hj
  have G : 0≤(j : ℚ)-i-1 := by
    have I : (i : ℚ)+1≤ j := by exact_mod_cast (show i+1≤ j by omega)
    linarith
  have H : ((i : ℚ)+1)*((j : ℚ)+1) ≤ (3/10)*((i : ℚ)+j+2)*((i : ℚ)+j+1) := by
    by_cases hz : i=0
    · subst i; push_cast
      nlinarith only [mul_nonneg (show (0:ℚ)≤ j-2 by linarith) (show (0:ℚ)≤ j+1 by positivity), hj']
    · have h1 : (1 : ℚ) ≤ i := by exact_mod_cast (show 1 ≤ i by omega)
      have A := mul_nonneg (show (0 : ℚ)≤ i-1 by linarith) (show (0 : ℚ)≤ i+1 by positivity)
      have B := mul_nonneg (show (0 : ℚ)≤2*i+3 by positivity) G
      have C := sq_nonneg ((j : ℚ)-i-1)
      nlinarith only [A,B,C]
  have C := mul_le_mul_of_nonneg_left H (show (0:ℚ)≤((i+j+2).choose (i+1) : ℚ) by positivity)
  have E := choose_pair_weight i j
  apply (mul_le_mul_iff_right₀ P).mp
  linear_combination C+E

private theorem phi_singleGeom_zero (B d : ℕ) :
    phi 0 B (singleGeom d) ≤ 1 := by
  cases d with
  | zero => simp [singleGeom,phi]
  | succ d =>
    rw [singleGeom_succ,phi_add,phi_one]
    have E : phi 0 B (momentX*singleGeom d)=0 := by
      simp [momentX,mul_assoc,phi,coeff_zero_X_mul]
    rw [E]
    simp

theorem phi_singleGeom_bound (d : ℕ) {K B : ℕ} (h : K<B) :
    phi K (K+B) (singleGeom d) ≤ (10/7)*phi K (K+B) 1 := by
  induction d generalizing K B with
  | zero => simpa [singleGeom,phi] using (show (0:ℚ)≤(10/7)*((K+B).choose K : ℚ) by positivity)
  | succ d ih =>
    cases K with
    | zero =>
      have E := phi_singleGeom_zero B (d+1)
      rw [zero_add,phi_one]
      norm_num
      linarith only [E]
    | succ K =>
      obtain ⟨B,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show B≠0 by omega)
      rw [singleGeom_succ,phi_add,
        show K+1+(B+1)=K+B+2 by omega,
        show K+B+2=(K+B)+2*1 by omega,
        ← pow_one momentX,phi_momentX_pow_mul (k:=K) (M:=K+B) 1 (by omega),phi_one]
      by_cases hB : B<2
      · have hb : B=1 := by omega
        have hk : K=0 := by omega
        subst B K
        have Z := phi_singleGeom_zero 1 d
        norm_num
        linarith only [Z]
      · have J := ih (K:=K) (B:=B) (by omega)
        rw [phi_one] at J
        have E := choose_pair_le K B (by omega) (by omega)
        linarith only [J,E]

theorem phi_X_singleGeom_bound (d : ℕ) {K B : ℕ} (h : K≤B) :
    phi K (K+B) (X*singleGeom d) ≤ (10/7)*phi K (K+B) X := by
  cases K with
  | zero => simp [phi,coeff_zero_X_mul]
  | succ K =>
    rw [show K+1+B=(K+B)+1 by omega,phi_X_mul,← mul_one (X : ℚ⟦X⟧),phi_X_mul]
    exact phi_singleGeom_bound d (by omega)

#print axioms phi_singleGeom_bound
#print axioms phi_X_singleGeom_bound

end HTTrees.ForestAnalytic
