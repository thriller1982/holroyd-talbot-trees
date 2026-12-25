module

public import HTTrees.C1GridAdjustment

@[expose] public section

namespace HTTrees.Exterior

open ForestAnalytic

theorem c1RowR_bracket {r : ℕ} (hr : 5≤r) :
    let n := min r 160
    0<c1RowRLow n ∧ c1RowRLow n≤c1SupportRatio r ∧
      c1SupportRatio r≤c1RowRHigh n ∧ c1RowRHigh n≤1/2 := by
  by_cases h : 160≤r
  · rw [min_eq_right h]
    simp only [c1RowRLow,c1RowRHigh,ite_true]
    have R : (160:ℚ)≤r := by exact_mod_cast h
    have H := (div_le_div_iff₀ (show (0:ℚ)<r by linarith) (by norm_num : (0:ℚ)<160)).mpr
      (mul_le_mul_of_nonneg_left R (show (0:ℚ)≤44/100 by norm_num))
    have L : (0:ℚ)≤(44/100 : ℚ)/r := by positivity
    unfold c1SupportRatio c1Rho
    refine ⟨by norm_num,by linarith only [H],by linarith only [L],by norm_num⟩
  · have hh : r≠160 := by omega
    rw [min_eq_left (by omega)]
    simp only [c1RowRLow,c1RowRHigh,hh,if_false,le_rfl,true_and]
    have R : (5:ℚ)≤r := by exact_mod_cast hr
    have E := (div_lt_iff₀ (show (0:ℚ)<r by linarith)).mpr
      (show (44/100 : ℚ)<(38766/100000)*(r:ℚ) from by linarith)
    have H : (0:ℚ)≤(44/100 : ℚ)/r := by positivity
    unfold c1SupportRatio c1Rho
    exact ⟨by linarith only [E],by linarith only [H]⟩

theorem c1_C13_transfer {r j : ℕ} (hr : 5≤r) {t : ℚ}
    (hj : 290≤j) (ht₀ : c1RowBottom j≤t) (ht₁ : t≤c1RowTop j)
    (hd₀ : 0≤c1RowDeltaMin (min r 160) j) (hδ : c1RowDeltaMin (min r 160) j≤c1Delta r t)
    (hCheck : c1RowW (min r 160) j/(c1RowBottom j+(1/2-c1RowRHigh (min r 160))*c1RowDeltaMin (min r 160) j) <
      1-c1RowTop j+(88/100)*(1/2-c1RowTop j)/(1-c1Rho)-(106/100)*(1-c1RowRLow (min r 160))) :
    let R := c1SupportRatio (r : ℚ)
    let Δ := c1Delta r t
    let m := (t+(1-R)*Δ)/2
    let mass := t+(1/2-R)*Δ
    0<m ∧ 0<mass ∧
      ((r-1 : ℕ) : ℚ)+t+c1RowW (min r 160) j/mass < (2*r : ℕ)*(2*m) := by
  let n := min r 160
  let R := c1SupportRatio (r : ℚ)
  let Δ := c1Delta r t
  let m := (t+(1-R)*Δ)/2
  let mass := t+(1/2-R)*Δ
  let u := c1RowBottom j+(1/2-c1RowRHigh n)*c1RowDeltaMin n j
  obtain ⟨_,Rlo,Rhi,Rhalf⟩ := c1RowR_bracket hr
  have E : 0<c1RowBottom j := by unfold c1RowBottom; positivity
  have D0 : 0≤Δ := hd₀.trans hδ
  have t0 : 0<t := E.trans_le ht₀
  have hu : 0<u := add_pos_of_pos_of_nonneg E (mul_nonneg (sub_nonneg.mpr Rhalf) hd₀)
  have Le : u≤mass := add_le_add ht₀ (mul_le_mul (sub_le_sub_left Rhi _) hδ hd₀
    (by linarith only [Rhi,Rhalf]))
  have hmass := hu.trans_le Le
  have hm : 0<m := div_pos (add_pos_of_pos_of_nonneg t0
    (mul_nonneg (by linarith only [Rhi,Rhalf]) D0)) (by norm_num)
  have V := (div_le_div_iff₀ hmass hu).mpr (mul_le_mul_of_nonneg_left Le (c1RowW_nonneg n j))
  change c1RowW n j/u < _ at hCheck
  have L := V.trans_lt hCheck
  have F := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (sub_le_sub_left ht₁ (1/2:ℚ)) (show (0:ℚ)≤88/100 by norm_num))
    (show (0:ℚ)≤1-c1Rho by norm_num [c1Rho])
  have K := mul_le_mul_of_nonneg_left (sub_le_sub_left Rlo 1) (show (0:ℚ)≤106/100 by norm_num)
  have S : c1RowW n j/mass < 1-t+(88/100)*(1/2-t)/(1-c1Rho)-(106/100)*(1-R) := by
    linarith only [L,F,K,ht₁]
  have rpos : (0:ℚ)<r := by exact_mod_cast (show 0<r by omega)
  have B : (2*(r : ℚ))*(2*m)-((r : ℚ)-1+t)=
      1-t+(88/100)*(1/2-t)/(1-c1Rho)-(106/100)*(1-R) := by
    dsimp only [m,Δ,R,c1Delta,c1SupportRatio]
    field_simp [rpos.ne',show (1:ℚ)-c1Rho≠0 by norm_num [c1Rho]] <;> ring
  change 0<m ∧ 0<mass ∧ (((r-1:ℕ):ℚ)+t+c1RowW n j/mass<(2*r : ℕ)*(2*m))
  refine ⟨hm,hmass,?_⟩
  rw [Nat.cast_sub (by omega : 1≤r),Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat]
  linarith only [S,B]

#print axioms c1_C13_transfer

end HTTrees.Exterior
