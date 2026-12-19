module

public import HTTrees.C1GridMargins
public import HTTrees.C1LowIsolateConsequences

@[expose] public section

namespace HTTrees.Exterior

open ExactCover PowerSeries ForestAnalytic
open scoped PowerSeries

variable {V : Type} [LinearOrder V] [Fintype V]

theorem c1_normalized_vertex_nonneg {G : SimpleGraph V} (hG : G.IsAcyclic)
    {r : ℕ} (hr : 0<r) (hm : IsAdmissible G Finset.univ (2*(r : ℤ))) (v : V) :
    0≤ c1Sigma G r v ∧ 0≤ c1D G r v ∧ 0≤ c1E G r v := by
  have P := (c1P_pos hG hr hm).le
  exact ⟨div_nonneg (vertexMomentL_coeffNN hG (Finset.mem_univ v) hr hm coeffNN_one) P,
    div_nonneg (vertexMomentL_coeffNN hG (Finset.mem_univ v) hr hm coeffNN_X) P,
    div_nonneg (vertexMomentL_coeffNN hG (Finset.mem_univ v) hr hm (coeffNN_X.mul coeffNN_X)) P⟩

theorem c1_row_basic_actual_ratios {G : SimpleGraph V} (hG : G.IsAcyclic)
    {r : ℕ} (hr : 5≤ r) (hm : IsAdmissible G Finset.univ (2*(r : ℤ))) (v : V) :
    c1D G r v≤ c1RowBasicH (min r 160)*c1Sigma G r v ∧
    c1E G r v≤ c1RowBasicE (min r 160)*c1D G r v := by
  have hp := c1P_pos hG (by omega) hm
  obtain ⟨s0,d0,_⟩ := c1_normalized_vertex_nonneg hG (by omega) hm v
  obtain ⟨F,L⟩ := forest_C1_link_basic_linear hG (Finset.mem_univ v) (by omega) hm
  have rq : (5:ℚ)≤ r := by exact_mod_cast hr
  have e₁ : ((2*r-1 : ℕ) : ℚ)=2*(r : ℚ)-1 := by rw [Nat.cast_sub (by omega),Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
  have e₂ : ((2*r-2 : ℕ) : ℚ)=2*(r : ℚ)-2 := by rw [Nat.cast_sub (by omega),Nat.cast_mul,Nat.cast_ofNat]
  rw [e₁,Nat.cast_sub (by omega : 1≤ r),Nat.cast_one] at F
  rw [e₂,Nat.cast_sub (by omega : 2≤ r),Nat.cast_ofNat] at L
  have K₁ := div_le_div_of_nonneg_right F hp.le
  have K₂ := div_le_div_of_nonneg_right L hp.le
  simp only [mul_div_assoc] at K₁ K₂
  change (2*(r:ℚ)-1)*c1D G r v≤((r:ℚ)-1)*c1Sigma G r v at K₁
  change (2*(r:ℚ)-2)*c1E G r v≤((r:ℚ)-2)*c1D G r v at K₂
  by_cases h : 160≤ r
  · rw [min_eq_right h,c1RowBasicH,c1RowBasicE,if_pos rfl,if_pos rfl]
    constructor
    · have nn := mul_nonneg (show 0≤(1/2:ℚ) by norm_num) s0
      have P := (mul_le_mul_iff_right₀ (show 0<2*(r:ℚ)-1 by linarith)).mp
        (show (2*(r:ℚ)-1)*c1D G r v≤(2*(r:ℚ)-1)*(1/2*c1Sigma G r v) by nlinarith only [K₁,nn])
      exact P
    · have P := (mul_le_mul_iff_right₀ (show 0<2*(r:ℚ)-2 by linarith)).mp
        (show (2*(r:ℚ)-2)*c1E G r v≤(2*(r:ℚ)-2)*(1/2*c1D G r v) by nlinarith only [K₂,d0])
      exact P
  · have hh : r≠160 := by omega
    rw [min_eq_left (by omega),c1RowBasicH,c1RowBasicE,if_neg hh,if_neg hh]
    constructor
    · rw [mul_comm _ (c1Sigma G r v),← mul_div_assoc]
      exact (le_div_iff₀ (show 0<2*(r:ℚ)-1 by linarith)).mpr (by simpa only [mul_comm] using K₁)
    · rw [mul_comm _ (c1D G r v),← mul_div_assoc]
      exact (le_div_iff₀ (show 0<2*(r:ℚ)-2 by linarith)).mpr (by simpa only [mul_comm] using K₂)

theorem c1_row_link_actual_ratios {G : SimpleGraph V} (hG : G.IsAcyclic)
    {r i : ℕ} (hr : 5≤ r) (hm : IsAdmissible G Finset.univ (2*(r : ℤ))) (v : V)
    (hI : (isolatedOn G (outsideClosed G Finset.univ v)).card≤ i) :
    c1D G r v≤ c1ReplayRoot (min r 160) 1 i*c1Sigma G r v ∧
    c1E G r v≤ c1ReplayRoot (min r 160) 2 i*c1D G r v := by
  have hp := c1P_pos hG (by omega) hm
  have c1_root (j : ℕ) (hj : j=1∨j=2) :
      c1LinkMean G Finset.univ r j v≤ c1ReplayRoot (min r 160) j i := by
    by_cases h : 160≤ r
    · rw [min_eq_right h,c1ReplayRoot,if_pos rfl]
      exact c1_link_mean_tail_root hG (Finset.mem_univ v) h hj hm hI
    · have h' : r≠160 := by omega
      rw [min_eq_left (by omega),c1ReplayRoot,if_neg h']
      exact c1_link_mean_finite_root hG (Finset.mem_univ v) (by omega) hj hm hI
  have y0 := c1_root 1 (Or.inl rfl)
  have y1 := c1_root 2 (Or.inr rfl)
  simp only [c1LinkMean,if_pos rfl,if_neg (by decide : (2:ℕ)≠1)] at y0 y1
  let J := outsideClosed G Finset.univ v
  have hj : IsAdmissible G J ((2*r-1 : ℕ) : ℤ) := by
    rw [show ((2*r-1 : ℕ) : ℤ)=2*(r : ℤ)-1 by omega]
    exact hm.outsideClosed (Finset.mem_univ v)
  have P₀ : 0<vertexMomentL G Finset.univ v r 1 := by
    rw [vertexMomentL_eq_phi G Finset.univ v (by omega),one_mul]
    exact phi_forest_positive hG hj (by omega)
  have P₁ : 0<vertexMomentL G Finset.univ v r X := by
    rw [vertexMomentL_eq_phi G Finset.univ v (by omega)]
    have E := phi_X_mul (r-2) (2*r-2) (forestH G J ((2*r-1 : ℕ) : ℤ))
    rw [show r-2+1=r-1 by omega,show 2*r-2+1=2*r-1 by omega] at E
    rw [E]
    exact phi_forest_positive hG hj (by omega)
  have L₀ := div_le_div_of_nonneg_right ((div_le_iff₀ P₀).mp y0) hp.le
  have L₁ := div_le_div_of_nonneg_right ((div_le_iff₀ P₁).mp y1) hp.le
  rw [mul_div_assoc] at L₀ L₁
  exact ⟨L₀,L₁⟩

theorem c1_leaf_factor_le_one {r : ℕ} (hr : 5≤ r) (i : ℕ) : c1LeafFactor r i≤1 := by
  have rq : (5 : ℚ)≤ r := by exact_mod_cast hr
  have H (j : ℚ) (hj : j≤3) :
      0≤1-(r-2 : ℕ)/(2*(r : ℚ)-j) ∧ 1-(r-2 : ℕ)/(2*(r : ℚ)-j)≤1 := by
    have hpos : 0<2*(r : ℚ)-j := by linarith
    have E₀ : 0≤(r-2 : ℕ)/(2*(r : ℚ)-j) := div_nonneg (by positivity) hpos.le
    have E₁ : (r-2 : ℕ)/(2*(r : ℚ)-j)≤1 := (div_le_iff₀ hpos).mpr (by
      rw [one_mul,Nat.cast_sub (by omega : 2≤ r),Nat.cast_ofNat]
      linarith)
    exact ⟨sub_nonneg.mpr E₁,sub_le_self _ E₀⟩
  unfold c1LeafFactor
  split
  · exact le_rfl
  · split
    · exact (H 2 (by norm_num)).2
    · simpa only [one_mul] using mul_le_mul (H 2 (by norm_num)).2 (H 3 (by norm_num)).2
        (H 3 (by norm_num)).1 (show (0:ℚ)≤1 by norm_num)

theorem c1_leaf_factor_sum_le {r : ℕ} (hr : 5≤ r) (i : ℕ) : c1LeafFactorSum r i≤ i := by
  have E := Finset.sum_le_sum (s:=Finset.range i) (f:=c1LeafFactor r) (g:=fun _ => (1:ℚ))
    (fun j _ => c1_leaf_factor_le_one hr j)
  simpa only [c1LeafFactorSum,Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_one,mul_one] using E

#print axioms c1_row_basic_actual_ratios
#print axioms c1_row_link_actual_ratios

end HTTrees.Exterior
