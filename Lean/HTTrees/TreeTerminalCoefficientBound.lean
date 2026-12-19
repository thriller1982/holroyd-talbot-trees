module

public import HTTrees.TreeTerminalGridInterpolation
public import HTTrees.TreeTerminalBranchGain

@[expose] public section

namespace HTTrees.Exterior

open ExactCover PowerSeries ForestAnalytic
open scoped PowerSeries

theorem matching_phi_terminal_poly (K N k : ℕ) :
    phi K N (X+(1-X)*(1+X)^k)=
      (N.choose K:ℚ)+∑ j∈Finset.range k,(k.choose (j+1):ℚ)*phi K N (X^(j+1)*(1-X)) := by
  have B : (1+X:ℚ⟦X⟧)^k=1+∑ j∈Finset.range k,C (k.choose (j+1):ℚ)*X^(j+1) := by
    rw [add_comm 1 X,add_pow,Finset.sum_range_succ']
    simp [mul_comm,mul_left_comm,mul_assoc,add_comm]
  have F : (X:ℚ⟦X⟧)+(1-X)*(1+X)^k=1+
      ∑ j∈Finset.range k,C (k.choose (j+1):ℚ)*(X^(j+1)*(1-X)) := by
    rw [B,mul_add,mul_one,← add_assoc,show (X:ℚ⟦X⟧)+(1-X)=1 by ring,Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun j _=>by ring
  rw [F,phi_add,phi_one,phi_sum]
  congr 1
  exact Finset.sum_congr rfl fun j _=>phi_C_mul _ _ _ _

def matchingTerminalConstant (k : ℕ) : ℚ := if k=5 then 6/100 else 415/10000

theorem matching_choose_terminal_slice {K B k : ℕ} (hB : 62≤B) (hK : K<B) (hk : k=5∨k=6) :
    phi K (K+B) (X^2)≤matchingTerminalConstant k*
      phi K (K+B) (X+(1-X)*(1+X)^k) := by
  let N := K+B
  let x := (K:ℚ)/(N:ℕ)
  let c := matchingTerminalConstant k
  let W : ℚ := N.choose K
  let term (j : ℕ) : ℚ := (k.choose (j+1):ℚ)*phi K N (X^(j+1)*(1-X))
  have Np : (0:ℚ)<N := by
    have H : 0<N := by dsimp [N]; omega
    exact_mod_cast H
  have W0 : 0≤W := by dsimp [W]; positivity
  have c0 : 0≤c := by dsimp [c,matchingTerminalConstant]; split <;> norm_num
  have X0 : 0≤x := by dsimp [x]; positivity
  have X1 : x<1/2 := by
    apply (div_lt_iff₀ Np).mpr
    have H : (K:ℚ)<B := by exact_mod_cast hK
    dsimp [N]; push_cast; linarith only [H]
  have U : phi K N (X^2)≤W*x^2 := matching_phi_square_upper K B (by omega)
  have f0 (j : ℕ) : 0≤term j := by
    unfold term N
    rw [matching_phi_complement_monomial K B (j+1) (by omega)]
    exact mul_nonneg (by positivity) (mul_nonneg W0
      (mul_nonneg (by positivity) (matching_falling_nonneg _ _ _)))
  change phi K N (X^2)≤c*phi K N (X+(1-X)*(1+X)^k)
  rw [matching_phi_terminal_poly]
  change phi K N (X^2)≤c*(W+∑ j∈Finset.range k,term j)
  by_cases small : x≤1/5
  · have C : (1/25:ℚ)≤c := by unfold c matchingTerminalConstant; split <;> norm_num
    have XX : x^2≤1/25 := by nlinarith only [mul_nonneg (sub_nonneg.mpr small) (show 0≤1/5+x by positivity)]
    calc
      _ ≤ W*x^2 := U
      _ ≤ W*c := mul_le_mul_of_nonneg_left (XX.trans C) W0
      _ ≤ _ := by
        rw [mul_comm W c]
        exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (Finset.sum_nonneg fun j _=>f0 j)) c0
  have cells : ∃ m : ℕ, 200≤m ∧ m<500 ∧ (m:ℚ)/1000≤x ∧ x≤((m:ℚ)+1)/1000 := by
    by_contra miss
    have Up (j : ℕ) (hj : j≤300) : ((200+j:ℕ):ℚ)/1000≤x := by
      induction j with
      | zero => norm_num; linarith only [small]
      | succ j ih =>
        have H := ih (by omega)
        have E : (((200+j):ℕ):ℚ)+1=((200+(j+1):ℕ):ℚ) := by push_cast; ring
        by_contra! h
        exact miss ⟨200+j,by omega,by omega,H,by linarith only [h,E]⟩
    have R := Up 300 le_rfl
    norm_num at R
    linarith only [R,X1]
  obtain ⟨m,hm,hm',ml,mr⟩ := cells
  let l := (m:ℚ)/1000
  let u := ((m:ℚ)+1)/1000
  have Hm : (200:ℚ)≤m := by exact_mod_cast hm
  have l0 : (1/5:ℚ)≤l := by dsimp [l]; linarith only [Hm]
  have lx : l≤x := ml
  have xu : x≤u := mr
  have u1 : u≤1/2 := by
    have H : (m:ℚ)+1≤500 := by exact_mod_cast (show m+1≤500 by omega)
    dsimp [u]; linarith only [H]
  have smallTerm (j : ℕ) (hj : j∈Finset.range k) :
      W*((1-u)*((k.choose (j+1):ℚ)*matchingGridProduct l (j+1)))≤term j := by
    have J : j+1≤6 := by have H := Finset.mem_range.mp hj; rcases hk with rfl|rfl <;> omega
    have p0 := matching_grid_product_nonneg l0 (lx.trans X1.le) J
    have Prod := matching_falling_product_cell K B hB l0 lx X1.le J
    have choose0 : (0:ℚ)≤(k.choose (j+1):ℕ) := by positivity
    have BJ : (1-u)≤(B:ℚ)/((N-(j+1):ℕ):ℚ) := by
      have K' : 62≤N := by dsimp [N]; omega
      have d1 : 0<((N-(j+1):ℕ):ℚ) := by exact_mod_cast (show 0<N-(j+1) by omega)
      have V : (B:ℚ)/(N:ℕ)=1-x := by
        dsimp only [x]
        field_simp [Np.ne']
        dsimp [N]; push_cast; ring
      have h := div_le_div_of_nonneg_left (show (0:ℚ)≤B by positivity) d1
        (show ((N-(j+1):ℕ):ℚ)≤N by exact_mod_cast Nat.sub_le N (j+1))
      linarith only [h,xu,V]
    have E := mul_le_mul BJ Prod p0 (show (0:ℚ)≤(B:ℚ)/((N-(j+1):ℕ):ℚ) by positivity)
    have R := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left E choose0) W0
    unfold term N
    rw [matching_phi_complement_monomial K B (j+1) (by omega)]
    simpa only [W,N,mul_assoc,mul_left_comm,mul_comm] using R
  have L := Finset.sum_le_sum smallTerm
  rw [← Finset.mul_sum,← Finset.mul_sum] at L
  change W*((1-u)*matchingGridSum k l)≤∑ j∈Finset.range k,term j at L
  rw [matching_grid_sum_eq hk] at L
  have G : u^2<c*(1+(1-u)*matchingTerminalLower k l) := by
    rcases hk with rfl|rfl
    · have E := matching_terminal_cells_5 m hm hm'
      exact of_decide_eq_true E
    · have E := matching_terminal_cells_6 m hm hm'
      exact of_decide_eq_true E
  have XU : x^2≤u^2 := by nlinarith only [mul_nonneg (sub_nonneg.mpr xu) (show 0≤u+x by linarith only [X0,xu])]
  calc
    _ ≤ W*x^2 := U
    _ ≤ W*(c*(1+(1-u)*matchingTerminalLower k l)) := mul_le_mul_of_nonneg_left (XU.trans G.le) W0
    _ = c*(W+W*((1-u)*matchingTerminalLower k l)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add le_rfl L) c0

#print axioms matching_choose_terminal_slice

end HTTrees.Exterior
