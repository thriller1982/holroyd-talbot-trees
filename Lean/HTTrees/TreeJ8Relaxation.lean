module

public import HTTrees.TreeLargeCounterexampleWindow

@[expose] public section

namespace HTTrees.Exterior

open ForestAnalytic

theorem j8_relaxation {r : ℕ} (hr : 62≤r) {a d : ℚ}
    (hd : d≤1/((r:ℚ)-1)) (h : a≤templateR-(35/100)/(r:ℚ)) :
    a+(34/100)*d≤templateR ∧
      templateQ0 a+(52/100)*d≤templateQ0 a+(53/100)/(r:ℚ) := by
  have R : (62:ℚ)≤r := by exact_mod_cast hr
  have r0 : 0<(r:ℚ) := by linarith
  have rm : 0<(r:ℚ)-1 := by linarith
  have T {b c : ℚ} (hB : 0≤b) (hBC : 62*b≤61*c) (hc : 0≤c-b) :
      b*d≤c/(r:ℚ) := by
    refine (mul_le_mul_of_nonneg_left hd hB).trans ?_
    rw [mul_one_div]
    apply (div_le_div_iff₀ rm r0).mpr
    have H := mul_nonneg hc (sub_nonneg.mpr R)
    nlinarith only [H,hBC]
  have A := T (b:=34/100) (c:=35/100) (by norm_num) (by norm_num) (by norm_num)
  have B := T (b:=52/100) (c:=53/100) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨by linarith only [A,h],add_le_add_right B _⟩

#print axioms j8_relaxation

theorem j8_component_parameter {K B r : ℕ} (hK : K≤B) (hB : r-1≤B) (hr : 62≤r) :
    let u : ℚ := (K:ℚ)/((K+B:ℕ):ℚ)
    let w : ℚ := 1/((K+B:ℕ):ℚ)
    0≤u ∧ u≤1/2 ∧ 0≤w ∧ w≤1/61 ∧ w*(1+u)≤1/((r:ℚ)-1) := by
  let k : ℚ := K
  let b : ℚ := B
  let u := k/(k+b)
  let w := 1/(k+b)
  have R : (62:ℚ)≤r := by exact_mod_cast hr
  have B : (r:ℚ)-1≤b := by
    have H : ((r-1:ℕ):ℚ)≤B := by exact_mod_cast hB
    rw [Nat.cast_sub (by omega),Nat.cast_one] at H
    exact H
  have Kq : k≤b := by dsimp only [k,b]; exact_mod_cast hK
  have K0 : 0≤k := by dsimp [k]; positivity
  have B0 : 0<b := by linarith
  have N0 : 0<k+b := by linarith
  have u0 : 0≤u := div_nonneg K0 N0.le
  have u1 : u≤1/2 := (div_le_iff₀ N0).mpr (by linarith)
  have E : w*(1+u)=(1-u^2)/b := by
    dsimp [w,u]
    field_simp [N0.ne',B0.ne']
    ring
  change _ ∧ _ ∧ _ ∧ _ ∧ _
  push_cast
  change 0≤u ∧ u≤1/2 ∧ 0≤w ∧ w≤1/61 ∧ w*(1+u)≤_
  refine ⟨u0,u1,by dsimp [w]; positivity,
    one_div_le_one_div_of_le (by norm_num) (by linarith),?_⟩
  rw [E]
  exact (div_le_div_of_nonneg_right (by nlinarith only [sq_nonneg u] : 1-u^2≤1) B0.le).trans
    (one_div_le_one_div_of_le (by linarith) B)

#print axioms j8_component_parameter

end HTTrees.Exterior
