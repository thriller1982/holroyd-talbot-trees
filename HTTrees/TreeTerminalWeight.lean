module

public import HTTrees.TreeTerminalMomentSplit
public import HTTrees.TreeTerminalLinkOrder

@[expose] public section

namespace HTTrees.Exterior

open ExactCover PowerSeries ForestAnalytic
open scoped PowerSeries

def matchingB (t δ : ℚ) : ℚ := t+(1-templateR)*δ

def matchingH0 (t δ : ℚ) : ℚ := t-(1+templateR)*δ

theorem matching_terminal_weight_scalar {t δ a d e E : ℚ}
    (δ0 : 0≤δ) (a0 : 0≤a) (d0 : δ≤d) (he : e≤(templateR-a)*d) (hSum : d+e=t-E) :
    matchingB t δ+a*δ+matchingLambda*max (matchingH0 t δ-E) 0≤t+d-e := by
  have P := mul_le_mul_of_nonneg_left d0 a0
  have W := mul_nonneg a0 (δ0.trans d0)
  have he' : e≤templateR*d := by linarith only [he,W]
  have LP : 0≤matchingLambda := by norm_num [matchingLambda,templateR]
  have R : matchingLambda*(1+templateR)=1-templateR := by norm_num [matchingLambda,templateR]
  have T := mul_le_mul_of_nonneg_left (show t-E≤(1+templateR)*d by linarith only [he',hSum]) LP
  rw [← mul_assoc,R] at T
  have H := mul_le_mul_of_nonneg_left d0 (show 0≤1-templateR by norm_num [templateR])
  unfold matchingB
  rcases le_total (matchingH0 t δ-E) 0 with h|h
  · rw [max_eq_right h,mul_zero]
    linarith only [H,P,he]
  · rw [max_eq_left h]
    unfold matchingH0
    nlinarith only [H,P,he,T,show matchingLambda*(1+templateR)*δ=(1-templateR)*δ by rw [R]]

/-- Actual terminal one-leaf support contribution (M6). -/
theorem matching_terminal_weight {n r : ℕ} {G : SimpleGraph (Fin n)} (hG : G.IsTree)
    (hr : 62≤r) (hm : IsAdmissible G Finset.univ (2*(r:ℤ)))
    (hn : 4*r≤n) (hn' : (n:ℚ)≤4441/1000*(r:ℚ)) {δ : ℚ} (hδ : 0≤δ)
    (hQ : c1Q G r≤1-δ) {s : Fin n} (hs : s∈matchingTerminalSupports G) :
    ∃ y c, LeafAt G y s ∧ c∈matchingCore G ∧ G.Adj s c ∧
      matchingB (c1T G r) δ+((5/100)*((n:ℚ)-4*r)+43/100)/r*δ+
        matchingLambda*max (matchingH0 (c1T G r) δ-c1E G r c) 0≤c1D G r s+c1D G r y := by
  obtain ⟨y,c,hy,hc,a,hne,H⟩ := matching_terminal_neighbors hs
  have J := matching_terminal_link_card hs
  rw [Fintype.card_fin] at J
  have R := matching_terminal_link_ratio hG.isAcyclic hr hm hn hn' J
  have P := c1P_pos hG.isAcyclic (by omega : 0<r) hm
  have S := matching_two_neighbor_moment_split hy a hne H P
  have U := c1_leaf_d_second P hy
  have L := c1_d_leaf_support P hy
  have star := (c1Sigma_le_Q (by omega) P y).trans hQ
  have nr : (4:ℚ)*r≤n := by exact_mod_cast hn
  have E := matching_terminal_weight_scalar hδ
    (a:=((5/100)*((n:ℚ)-4*r)+43/100)/r) (by positivity)
    (show δ≤c1D G r s by linarith only [L,star]) R.le S
  exact ⟨y,c,hy,hc,a,E.trans_eq (by linarith only [U])⟩

#print axioms matching_terminal_weight

end HTTrees.Exterior
