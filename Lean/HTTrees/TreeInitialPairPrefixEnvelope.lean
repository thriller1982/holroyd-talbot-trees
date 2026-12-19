module

public import HTTrees.TreeInitialPairDyadicGrid
public import HTTrees.TreeInitialPairGridScalars
public import HTTrees.PrefixCapComplete

@[expose] public section

namespace HTTrees.Exterior

open ForestAnalytic PowerSeries
open scoped PowerSeries

theorem pair_grid_prob_bounds {a i j : ℕ} (ha : a≤2) (hj : j≤10) :
    0≤pairGridProb a i j ∧ pairGridProb a i j≤1 := by
  let T : ℚ := -(20/1000)+(205/1000)*(a:ℚ)+(23/100)*(j:ℚ)-(31/100)*(i:ℚ)
  have A : (a:ℚ)≤2 := by exact_mod_cast ha
  have J : (j:ℚ)≤10 := by exact_mod_cast hj
  have U : max 0 T≤3 := by
    apply max_le (by norm_num)
    dsimp only [T]
    have I : 0≤(i:ℚ) := by positivity
    linarith only [A,J,I]
  change 0≤(38766/100000:ℚ)+max 0 T/↑(60+a:ℕ) ∧ (38766/100000:ℚ)+max 0 T/↑(60+a:ℕ)≤1
  constructor
  · exact add_nonneg (by norm_num) (div_nonneg (le_max_left _ _) (by positivity))
  · have V : max 0 T/((60+a:ℕ):ℚ)≤1/20 := by
      apply (div_le_iff₀ (by positivity)).mpr
      push_cast
      have I : 0≤(a:ℚ) := by positivity
      linarith only [U,I]
    linarith only [V]

theorem pair_grid_cdf_bounds {a d i j z : ℕ} (ha : a≤2) (hj : d+i+j≤10) :
    0≤pairGridCdf a d i j z ∧ pairGridCdf a d i j z≤1 := by
  induction d generalizing i j z with
  | zero => simp [pairGridCdf]; split <;> norm_num
  | succ d ih =>
    obtain ⟨p0,p1⟩ := pair_grid_prob_bounds (a:=a) (i:=i) (j:=j) ha (by omega)
    rw [pairGridCdf]
    split
    · obtain ⟨q0,q1⟩ := ih (i:=i+1) (j:=j) (z:=z) (by omega)
      exact ⟨mul_nonneg p0 q0,(mul_le_mul_of_nonneg_left q1 p0).trans (by simpa using p1)⟩
    · obtain ⟨q0,q1⟩ := ih (i:=i) (j:=j+1) (z:=z-2^d) (by omega)
      exact ⟨add_nonneg p0 (mul_nonneg (sub_nonneg.mpr p1) q0),by
        have W := mul_le_mul_of_nonneg_left q1 (sub_nonneg.mpr p1)
        linarith only [W]⟩

theorem pair_grid_step_cap {a k i j : ℕ}
    (hka : (a=0 ∧ 60≤k) ∨ (a=2 ∧ 62≤k)) (hij : i+j≤9)
    {H : ℚ⟦X⟧} (hH : CoeffNN H) (hE : SmoothNN (differentialE (2*(k:ℚ)) H)) :
    phi (k-i) (2*k-a-i-j) (X*H)≤pairGridProb a i j*phi (k-i) (2*k-a-i-j) H := by
  have ha : a≤2 := by rcases hka with ⟨rfl,_⟩|⟨rfl,_⟩ <;> omega
  have hk : 60+a≤k := by rcases hka with ⟨rfl,_⟩|⟨rfl,_⟩ <;> omega
  have P : phi (k-i) (2*k-a-i-j) (X*H)≤
      (38766/100000+prefixAdjustment false a 0 i j/(k:ℚ))*phi (k-i) (2*k-a-i-j) H := by
    by_cases h : k≤99
    · exact prefix_phi_cap_extra h hka hij hH hE
    · exact prefix_phi_cap_regular (s:=0) (by omega) ha hij (by norm_num) (by norm_num) hH
        (by simpa only [add_zero] using hE)
  refine P.trans (mul_le_mul_of_nonneg_right ?_ (phi_nonneg _ _ hH))
  unfold pairGridProb
  apply add_le_add_right
  simp only [prefixAdjustment,Bool.false_eq_true,ite_false,mul_zero,sub_zero]
  let T : ℚ := -(20/1000)+(205/1000)*(a:ℚ)+(23/100)*(j:ℚ)-(31/100)*(i:ℚ)
  change T/(k:ℚ)≤max 0 T/((60+a:ℕ):ℚ)
  have K : (0:ℚ)<k := by exact_mod_cast (show 0<k by omega)
  have G : (0:ℚ)<↑(60+a:ℕ) := by positivity
  have W : ((60+a:ℕ):ℚ)≤k := by exact_mod_cast hk
  by_cases t : 0≤T
  · rw [max_eq_right t]
    exact div_le_div_of_nonneg_left t G W
  · exact (div_nonpos_of_nonpos_of_nonneg (le_of_not_ge t) K.le).trans (div_nonneg (le_max_left _ _) G.le)

theorem pair_grid_conditional_envelope {a k : ℕ}
    (hka : (a=0 ∧ 60≤k) ∨ (a=2 ∧ 62≤k))
    {H : ℚ⟦X⟧} (hH : CoeffNN H) (hE : SmoothNN (differentialE (2*(k:ℚ)) H))
    (d i j z : ℕ) (hij : d+i+j≤10) :
    phi (k-i) (2*k-a-i-j) (H*initialGridPoly d z)≤
      pairGridCdf a d i j z*phi (k-i) (2*k-a-i-j) H := by
  have hk : 60≤k := by rcases hka with ⟨_,h⟩|⟨_,h⟩ <;> omega
  have ha : a≤2 := by rcases hka with ⟨rfl,_⟩|⟨rfl,_⟩ <;> omega
  induction d generalizing i j z with
  | zero =>
    simp only [initialGridPoly,pairGridCdf]
    by_cases hz : z=0 <;> simp [hz,phi]
  | succ d ih =>
    let p := k-i
    let M := 2*k-a-i-j
    let cp := pairGridProb a i j
    have pe : k-(i+1)+1=p := by dsimp [p]; omega
    have e₁ : 2*k-a-(i+1)-j+1=M := by dsimp [M]; omega
    have e₂ : 2*k-a-i-(j+1)+1=M := by dsimp [M]; omega
    have S (f : ℚ⟦X⟧) : phi p M (H*(X*f))=phi (k-(i+1)) (2*k-a-(i+1)-j) (H*f) := by
      rw [show H*(X*f)=X*(H*f) by ring]
      have K := phi_X_mul (k-(i+1)) (2*k-a-(i+1)-j) (H*f)
      rwa [pe,e₁] at K
    have F (f : ℚ⟦X⟧) : phi p M (H*((1-X)*f))=phi p (2*k-a-i-(j+1)) (H*f) := by
      rw [show H*((1-X)*f)=(1-X)*(H*f) by ring]
      have K := phi_pascal (k:=p) (M:=2*k-a-i-(j+1)) (by dsimp [p]; omega) (H*f)
      rwa [e₂] at K
    have S0 : phi (k-(i+1)) (2*k-a-(i+1)-j) H=phi p M (X*H) := by
      have K := S (1:ℚ⟦X⟧)
      rw [mul_one,mul_one,mul_comm H X] at K
      exact K.symm
    have F0 : phi p (2*k-a-i-(j+1)) H=phi p M H-phi p M (X*H) := by
      have K := F (1:ℚ⟦X⟧)
      rw [mul_one,mul_one,mul_sub,mul_one,phi_sub,mul_comm H X] at K
      exact K.symm
    have P := pair_grid_step_cap (k:=k) (a:=a) (i:=i) (j:=j) hka (by omega) hH hE
    change phi p M (X*H)≤cp*phi p M H at P
    change phi p M (H*initialGridPoly (d+1) z)≤_
    rw [initialGridPoly,pairGridCdf]
    by_cases h : z≤2^d
    · rw [ite_eq_left h,ite_eq_left h,S]
      have I := ih (i+1) j z (by omega)
      rw [S0] at I
      have C := (pair_grid_cdf_bounds (d:=d) (i:=i+1) (j:=j) (z:=z) ha (by omega)).1
      exact I.trans ((mul_le_mul_of_nonneg_left P C).trans_eq (by ring))
    · rw [ite_eq_right h,ite_eq_right h,mul_add,phi_add,F,mul_comm H X]
      have I := ih i (j+1) (z-2^d) (by omega)
      change phi p (2*k-a-i-(j+1)) _≤_ at I
      rw [F0] at I
      let cdf := pairGridCdf a d i (j+1) (z-2^d)
      have C := (pair_grid_cdf_bounds (d:=d) (i:=i) (j:=j+1) (z:=z-2^d) ha (by omega)).2
      have X := mul_le_mul_of_nonneg_right P (sub_nonneg.mpr C)
      change _≤(cp+(1-cp)*cdf)*phi p M H
      linarith only [X,I]

#print axioms pair_grid_conditional_envelope

end HTTrees.Exterior
