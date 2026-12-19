module

public import HTTrees.ForestLowNormalizedCoefficients
public import HTTrees.CentralQuotaForest
public import HTTrees.TransitionSmallArithmetic

@[expose] public section

namespace HTTrees.Exterior

open PowerSeries ForestAnalytic
open scoped PowerSeries

private theorem w2_matches {r : ℕ} (hr : 4≤r) :
    transitionW r 2=c1TreeCoefTwoLower (r : ℚ) 0 := by
  rw [transitionW,transitionFastChoose_eq,Nat.cast_choose_two ℚ]
  push_cast
  unfold c1TreeCoefTwoLower
  ring

private theorem w3_matches {r : ℕ} (hr : 4≤r) :
    transitionW r 3=c1TreeCoefThreeLower (r : ℚ) 0 := by
  rw [transitionW,transitionFastChoose_eq,rat_choose_three (by omega)]
  push_cast
  unfold c1TreeCoefThreeLower
  ring

private theorem tree_w_scaled {H : ℚ⟦X⟧} {r : ℕ} {h A : ℚ}
    (hH : CoeffNN H) (hE : SmoothNN (differentialE h H)) (hh : 2*(r : ℚ)≤h)
    (h₂ : A*transitionW r 2≤coeff 2 H) (h₃ : A*transitionW r 3≤coeff 3 H)
    (i : ℕ) (hi : 2 ≤ i) :
    A*transitionW r i≤coeff i H := by
  induction i with
  | zero => omega
  | succ i ih =>
    by_cases h2 : i=1
    · simpa [h2] using h₂
    by_cases h3 : i=2
    · simpa [h3] using h₃
    have I : 3 ≤ i := by omega
    let B : ℚ := (2*r-5*i : ℕ)
    have B0 : 0≤B := by positivity
    have H₀ : B≤max (h-5*(i : ℚ)) 0 := by
      by_cases Z : 5*i≤2*r
      · unfold B
        rw [Nat.cast_sub Z]
        push_cast
        exact (sub_le_sub_right hh _).trans (le_max_left _ _)
      · unfold B
        rw [Nat.sub_eq_zero_of_le (by omega),Nat.cast_zero]
        exact le_max_right _ _
    have W : transitionW r (i+1)=B*transitionW r i/((i : ℚ)+1) := by
      conv_lhs => rw [show i+1=(i-3)+4 by omega,transitionW]
      rw [show i-3+3=i by omega,show i-3+4=i+1 by omega,Nat.cast_succ]
    rw [W,← mul_div_assoc]
    apply (div_le_iff₀ (by positivity : 0<(i : ℚ)+1)).mpr
    rw [mul_left_comm A B, mul_comm (coeff (i+1) H)]
    exact ((mul_le_mul_of_nonneg_left (ih (by omega)) B0).trans
      (mul_le_mul_of_nonneg_right H₀ (hH i))).trans (centralCoeff_growth hH hE i)

private theorem norm_binom_pair_bound {r : ℕ} (hr : 4≤r) :
    ((2*r-1).choose (r-1) : ℚ)≤(2*(r : ℚ)-4)*((2*r-2).choose (r-2) : ℚ) := by
  let B₀ : ℚ := ((2*r-1).choose (r-1) : ℕ)
  let B₁ : ℚ := ((2*r-2).choose (r-2) : ℕ)
  have E := Nat.add_one_mul_choose_eq (2*r-2) (r-2)
  rw [show 2*r-2+1=2*r-1 by omega,show r-2+1=r-1 by omega] at E
  have E' := congrArg (fun x : ℕ => (x:ℚ)) E
  push_cast [Nat.cast_sub (show 1≤r by omega),Nat.cast_sub (show 1≤2*r by omega)] at E'
  change (2*(r : ℚ)-1)*B₁=B₀*((r : ℚ)-1) at E'
  have r4 : (4:ℚ)≤r := by exact_mod_cast hr
  have r1 : 0<(r : ℚ)-1 := by linarith
  have r2 : 2*(r : ℚ)-1≤(2*(r : ℚ)-4)*((r : ℚ)-1) := by
    nlinarith [mul_nonneg (show 0≤(r : ℚ)-4 by linarith) (show 0≤2*(r : ℚ)-2 by linarith)]
  apply (mul_le_mul_iff_left₀ r1).mp
  change B₀*((r : ℚ)-1)≤((2*(r : ℚ)-4)*B₁)*((r : ℚ)-1)
  have K := mul_le_mul_of_nonneg_right r2 (show 0≤B₁ by positivity)
  linarith only [K,E']

theorem tree_small_normalization {V : Type*} [LinearOrder V] [Fintype V] {G : SimpleGraph V}
    (hG : G.IsTree) {r : ℕ} (hr : 4≤r) (hn : 4*r≤Fintype.card V)
    (hm : IsAdmissible G Finset.univ (2*(r : ℤ))) :
    transitionP r*((Fintype.card V : ℚ)-4)/(4*r-4)≤momentL G Finset.univ r X := by
  let N : ℚ := Fintype.card V
  let d := N-4*r
  let A := 1+d/(4*r-4)
  let H := forestH G Finset.univ (2*(r : ℤ))
  let B (i : ℕ) : ℚ := ((2*r-1-i).choose (r-1-i) : ℕ)
  have d0 : 0≤d := sub_nonneg.mpr (by dsimp only [N]; exact_mod_cast hn)
  have row : (4:ℚ)≤r := by exact_mod_cast hr
  have den : 0<4*(r : ℚ)-4 := by linarith
  have hW := tree_coeff23_lower hG hr hn
  have hL := tree_coeff23_linear_scale row d0
  have hcast : ((2*r : ℕ) : ℤ)=2*(r : ℤ) := by omega
  rw [hcast] at hW
  have h₂ : A*transitionW r 2≤coeff 2 H := by
    rw [w2_matches hr,mul_comm A]
    exact hW.1 ▸ hL.1
  have h₃ : A*transitionW r 3≤coeff 3 H := by
    rw [w3_matches hr,mul_comm A]
    exact hL.2.trans hW.2
  have E := forest_differential hG.isAcyclic Finset.univ hm
  have hW' : ∀ i ≥ 2,A*transitionW r i≤coeff i H :=
    tree_w_scaled (coeffNN_forestH hG.isAcyclic hm) E (by
      push_cast
      change 2*(r : ℚ)≤N-2*r
      linarith only [d0,show d=N-4*r from rfl]) h₂ h₃
  have H0 : coeff 0 H=1 := by dsimp only [H]; rw [← hcast]; exact forestH_coeff_zero_nat G Finset.univ (2*r)
  have H1 : coeff 1 H=N-2*r := by
    dsimp only [H]
    rw [← hcast,forestH_coeff_at_one G Finset.univ (by omega),Finset.card_univ]
    push_cast; rfl
  have HB : B 0≤(2*(r : ℚ)-4)*B 1 := by
    simpa only [B,Nat.sub_zero,show 2*r-1-1=2*r-2 by omega,show r-1-1=r-2 by omega]
      using norm_binom_pair_bound hr
  have HS : (∑ i∈Finset.range 2,A*transitionW r i*B i)≤∑ i∈Finset.range 2,coeff i H*B i := by
    simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,transitionW,H0,H1,one_mul]
    have K : B 0+2*(r : ℚ)*B 1≤(4*r-4)*B 1 := by linarith only [HB]
    have K' := mul_le_mul_of_nonneg_left K (div_nonneg d0 den.le)
    have K'' : (d/(4*r-4))*(B 0+2*(r : ℚ)*B 1)≤d*B 1 := by
      rwa [← mul_assoc,div_mul_cancel₀ d den.ne'] at K'
    dsimp only [A]
    dsimp only [d] at K''
    dsimp only [d]
    linarith only [K'']
  have HS' : (∑ i∈Finset.range r,A*transitionW r i*B i)≤∑ i∈Finset.range r,coeff i H*B i := by
    have split (f : ℕ→ℚ) : (∑ i∈Finset.range r,f i)=
        (∑ i∈Finset.range 2,f i)+(∑ i∈Finset.range (r-2),f (2+i)) := by
      conv_lhs => rw [← show 2+(r-2)=r by omega,Finset.sum_range_add]
    rw [split (fun i => A*transitionW r i*B i),split (fun i => coeff i H*B i)]
    apply add_le_add HS
    exact Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right (hW' _ (by omega)) (by positivity))
  have P₀ : momentL G Finset.univ r X=∑ i∈Finset.range r,coeff i H*B i := by
    have E := phi_X_mul (r-1) (2*r-1) H
    rw [show r-1+1=r by omega,show 2*r-1+1=2*r by omega] at E
    rw [momentL_eq_phi,E,phi,show r-1+1=r by omega]
  have L : (∑ i∈Finset.range r,A*transitionW r i*B i)=A*transitionP r := by
    unfold transitionP
    rw [Finset.mul_sum]
    simp only [transitionFastChoose_eq,B,mul_assoc]
  have A' : A=(N-4)/(4*r-4) := by
    apply (eq_div_iff den.ne').mpr
    dsimp only [A]
    rw [add_mul,div_mul_cancel₀ d den.ne']
    dsimp [d]
    ring
  rw [L,← P₀,A'] at HS'
  simpa only [div_mul_eq_mul_div,mul_comm (N-4)] using HS'

#print axioms tree_small_normalization

end HTTrees.Exterior
