module

public import HTTrees.C1ActualRatios
public import HTTrees.C1ScalarReplay

@[expose] public section

namespace HTTrees.ForestAnalytic

open PowerSeries ExactCover
open scoped PowerSeries

variable {V : Type*} [DecidableEq V]

noncomputable def c1LinkMean (G : SimpleGraph V) (D : Finset V) (r j : ℕ) (v : V) : ℚ :=
  if j=1 then vertexMomentL G D v r X / vertexMomentL G D v r 1
  else vertexMomentL G D v r (X*X) / vertexMomentL G D v r X

private theorem c1_cast_sub_max (n i : ℕ) :
    ((n-i : ℕ) : ℚ)=max ((n : ℚ)-i) 0 := by
  by_cases h : i≤ n
  · have H : (i : ℚ)≤ n := by exact_mod_cast h
    rw [Nat.cast_sub h,max_eq_left (sub_nonneg.mpr H)]
  · have H : (n : ℚ)≤ i := by exact_mod_cast (show n≤ i by omega)
    rw [Nat.sub_eq_zero_of_le (by omega),Nat.cast_zero,max_eq_right (sub_nonpos.mpr H)]

private theorem c1_momentGain_eps_antitone {ε δ y : ℚ}
    (hε : 0≤ε) (hεδ : ε≤δ) (hy0 : 0≤ y) (hy1 : y≤1/2) :
    c1MomentGain δ y≤ c1MomentGain ε y := by
  have E : c1MomentDenom ε y≤ c1MomentDenom δ y := by
    unfold c1MomentDenom
    have H := max_le_max (le_rfl : (0:ℚ)≤0)
      (show (y^2-δ)/3≤(y^2-ε)/3 by linarith)
    linarith
  exact (div_le_div_iff₀ (c1MomentDenom_pos (hε.trans hεδ) hy0 hy1) (c1MomentDenom_pos hε hy0 hy1)).mpr
    (mul_le_mul_of_nonneg_left E (mul_nonneg hy0 (by linarith)))

private theorem c1Epsilon_nonneg (k : ℕ) : 0≤c1Epsilon k := by
  unfold c1Epsilon
  split
  · norm_num
  · rename_i h
    have H : (1:ℚ)≤k := by exact_mod_cast (show 1≤k by omega)
    exact div_nonneg (by norm_num) (by linarith)

theorem c1_link_mean_constraints {G : SimpleGraph V} (hG : G.IsAcyclic)
    {D : Finset V} {v : V} (hv : v∈D) {r j : ℕ} (hr : 4≤ r) (hj : j=1∨j=2)
    (hm : IsAdmissible G D (2*(r : ℤ))) :
    let y := c1LinkMean G D r j v
    let i := (isolatedOn G (outsideClosed G D v)).card
    0≤ y ∧ y≤1/2 ∧
    c1MomentTest (2*r-j : ℕ) (2*r-1-i : ℕ) (c1Epsilon (r-j)) y≤(r-j : ℕ) := by
  have L := forest_C1_link_ratio hG hv hr hm
  have M := forest_C1_link_means hG hv hr hm
  let i := (isolatedOn G (outsideClosed G D v)).card
  dsimp only [c1LinkMean]
  rcases hj with rfl|rfl
  · rw [if_pos rfl,c1MomentTest,c1Epsilon,if_neg (by omega),c1_cast_sub_max (2*r-1) ((isolatedOn G (outsideClosed G D v)).card)]
    have E₀ : ((2*r-1 : ℕ) : ℚ) = 2*(r : ℚ)-1 := by rw [Nat.cast_sub (by omega),Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
    rw [E₀,show ((r-1 : ℕ) : ℚ)-1=(r : ℚ)-2 by rw [Nat.cast_sub (by omega),Nat.cast_one]; ring]
    exact ⟨M.1.1,M.1.2,by simpa only [E₀] using L.1⟩
  · rw [if_neg (by decide : (2 : ℕ)≠1),c1MomentTest,c1Epsilon,if_neg (by omega),c1_cast_sub_max (2*r-1) ((isolatedOn G (outsideClosed G D v)).card)]
    have E₀ : ((2*r-1 : ℕ) : ℚ) = 2*(r : ℚ)-1 := by rw [Nat.cast_sub (by omega),Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
    rw [E₀,show ((r-2 : ℕ) : ℚ)-1=(r : ℚ)-3 by rw [Nat.cast_sub (by omega),Nat.cast_ofNat]; ring]
    exact ⟨M.2.1,M.2.2,L.2⟩

theorem c1_link_mean_finite_root {G : SimpleGraph V} (hG : G.IsAcyclic)
    {D : Finset V} {v : V} (hv : v∈D) {r j i : ℕ} (hr : 4≤ r) (hj : j=1∨j=2)
    (hm : IsAdmissible G D (2*(r : ℤ))) (hI : (isolatedOn G (outsideClosed G D v)).card≤ i) :
    c1LinkMean G D r j v≤ c1FiniteRoot r j i := by
  obtain ⟨h0,h1,hT⟩ := c1_link_mean_constraints hG hv hr hj hm
  have e0 : 0≤ c1Epsilon (r-j) := c1Epsilon_nonneg _
  have hD : ((2*r-1-i : ℕ) : ℚ)≤((2*r-1-(isolatedOn G (outsideClosed G D v)).card : ℕ) : ℚ) :=
    by exact_mod_cast Nat.sub_le_sub_left hI (2*r-1)
  have hTest : c1MomentTest (2*r-j : ℕ) (2*r-1-i : ℕ) (c1Epsilon (r-j)) (c1LinkMean G D r j v)≤(r-j : ℕ) :=
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right hD (c1MomentGain_nonneg e0 h0 h1))).trans hT
  have hM : (0 : ℚ)<((2*r-j : ℕ) : ℚ) := by exact_mod_cast (show 0<2*r-j by rcases hj with rfl|rfl <;> omega)
  have hBound : ((2*r-1-i : ℕ) : ℚ)≤((2*r-j : ℕ) : ℚ)+1 := by
    have H : (2*r-1-i : ℕ)≤(2*r-j : ℕ)+1 := by rcases hj with rfl|rfl <;> omega
    exact_mod_cast H
  have hm1 : (1 : ℚ)≤((2*r-j : ℕ) : ℚ) := by exact_mod_cast (show 1≤2*r-j by rcases hj with rfl|rfl <;> omega)
  exact c1Bisect_upper (by positivity) (by linarith [hBound,hm1]) e0 hTest 24 (by norm_num) (by norm_num) le_rfl h1

theorem c1_link_mean_tail_root {G : SimpleGraph V} (hG : G.IsAcyclic)
    {D : Finset V} {v : V} (hv : v∈D) {r j i : ℕ} (hr : 160≤ r) (hj : j=1∨j=2)
    (hm : IsAdmissible G D (2*(r : ℤ))) (hI : (isolatedOn G (outsideClosed G D v)).card≤ i) :
    c1LinkMean G D r j v≤ c1TailRoot j i := by
  let y := c1LinkMean G D r j v
  let a := (160 : ℚ)/r
  let M : ℚ := (2*r-j : ℕ)
  let D' : ℚ := (2*r-1-(isolatedOn G (outsideClosed G D v)).card : ℕ)
  let ε := c1Epsilon (r-j)
  obtain ⟨h0,h1,hT⟩ := c1_link_mean_constraints hG hv (by omega) hj hm
  have hr' : (160 : ℚ)≤ r := by exact_mod_cast hr
  have rpos : (0 : ℚ)<r := by linarith
  have j2 : j≤2 := by rcases hj with rfl|rfl <;> omega
  have hjr : j≤ r := by omega
  have hI' : (((isolatedOn G (outsideClosed G D v)).card : ℕ) : ℚ)≤ i := by exact_mod_cast hI
  have aa : 0≤ a := by dsimp [a]; positivity
  have aug : (r-j : ℕ)≥158 := by omega
  have Eε : ε≤ c1Epsilon 158 := by
    unfold ε c1Epsilon
    rw [if_neg (by omega),if_neg (by decide : ¬158≤1)]
    have E : (158 : ℚ)≤((r-j : ℕ) : ℚ) := by exact_mod_cast aug
    apply (div_le_div_iff₀ (by linarith) (by norm_num)).mpr
    norm_num at ⊢
    linarith
  have ε0 : 0≤ε := c1Epsilon_nonneg _
  have M0 : ((320-j : ℕ) : ℚ)≤ a*M := by
    dsimp [a,M]
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ rpos).mpr
    rw [Nat.cast_sub (by omega : j≤320),Nat.cast_sub (by omega : j≤2*r),Nat.cast_mul]
    norm_num
    have E := mul_nonneg (show (0:ℚ)≤ j by positivity) (show (0:ℚ)≤ r-160 by linarith)
    linarith only [E]
  have D0 : ((319-i : ℕ) : ℚ)≤ a*D' := by
    dsimp only [a,D']
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ rpos).mpr
    rw [c1_cast_sub_max,c1_cast_sub_max,Nat.cast_sub (by omega : 1≤2*r),Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
    rw [max_mul_of_nonneg _ _ rpos.le,zero_mul]
    apply max_le
    · have E := mul_nonneg (show (0:ℚ)≤1+(i : ℚ) by positivity) (show (0:ℚ)≤ r-160 by linarith)
      have F := mul_le_mul_of_nonneg_left (le_max_left (2*(r:ℚ)-1-((isolatedOn G (outsideClosed G D v)).card : ℚ)) 0)
        (by norm_num : (0:ℚ)≤160)
      norm_num at ⊢
      nlinarith only [E,F,hI']
    · exact mul_nonneg (by norm_num) (le_max_right _ _ : 0≤max (2*(r : ℚ)-1-(isolatedOn G (outsideClosed G D v)).card) 0)
  have G0 := c1_momentGain_eps_antitone ε0 Eε h0 h1
  have hf0 := c1MomentGain_nonneg (ε0.trans Eε) h0 h1
  have L : c1MomentTest (320-j : ℕ) (319-i : ℕ) (c1Epsilon 158) y≤ a*c1MomentTest M D' ε y := by
    unfold c1MomentTest
    rw [mul_add,← mul_assoc a M,← mul_assoc a D']
    exact add_le_add (mul_le_mul_of_nonneg_right M0 h0)
      (mul_le_mul D0 G0 hf0 (mul_nonneg aa (by dsimp only [D']; positivity)))
  have K : a*((r-j : ℕ) : ℚ)≤160 := by
    dsimp only [a]
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ rpos).mpr
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.sub_le r j) (by norm_num)
  have F : c1MomentTest (320-j : ℕ) (319-i : ℕ) (c1Epsilon 158) y≤160 :=
    L.trans ((mul_le_mul_of_nonneg_left hT aa).trans K)
  have HM : (318 : ℚ)≤((320-j : ℕ) : ℚ) := by exact_mod_cast (show 318≤320-j by omega)
  have HD : ((319-i : ℕ) : ℚ)≤319 := by exact_mod_cast Nat.sub_le 319 i
  exact c1Bisect_upper (by positivity) (by linarith only [HM,HD]) (ε0.trans Eε)
    F 24 (by norm_num) (by norm_num) le_rfl h1

#print axioms c1_link_mean_finite_root
#print axioms c1_link_mean_tail_root

end HTTrees.ForestAnalytic
