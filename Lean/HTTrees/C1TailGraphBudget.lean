module

public import HTTrees.C1TailAnalytic

@[expose] public section

namespace HTTrees.Exterior

open ExactCover PowerSeries ForestAnalytic
open scoped PowerSeries

variable {V : Type} [LinearOrder V] [Fintype V]

private theorem cast_sub_max_tail (n i : ℕ) :
    ((n-i : ℕ) : ℚ)=max ((n : ℚ)-i) 0 := by
  by_cases h : i≤ n
  · have H : (i : ℚ)≤ n := by exact_mod_cast h
    rw [Nat.cast_sub h,max_eq_left (sub_nonneg.mpr H)]
  · have H : (n : ℚ)≤ i := by exact_mod_cast (show n≤ i by omega)
    rw [Nat.sub_eq_zero_of_le (by omega),Nat.cast_zero,max_eq_right (sub_nonpos.mpr H)]

theorem c1_first_raw_pos {G : SimpleGraph V} (hG : G.IsAcyclic)
    {r : ℕ} (hr : 4≤ r) (hm : IsAdmissible G Finset.univ (2*(r : ℤ))) (v : V) :
    0<vertexMomentL G Finset.univ v r 1 ∧ 0<vertexMomentL G Finset.univ v r X := by
  let J := outsideClosed G Finset.univ v
  let H := forestH G J ((2*r-1 : ℕ) : ℤ)
  have hj : IsAdmissible G J ((2*r-1 : ℕ) : ℤ) := by
    rw [show ((2*r-1 : ℕ) : ℤ)=2*(r : ℤ)-1 by omega]
    exact hm.outsideClosed (Finset.mem_univ v)
  constructor
  · rw [vertexMomentL_eq_phi G Finset.univ v (by omega),one_mul]
    exact phi_forest_positive hG hj (by omega)
  · rw [vertexMomentL_eq_phi G Finset.univ v (by omega)]
    have R := phi_X_mul (r-2) (2*r-2) H
    rw [show r-2+1=r-1 by omega,show 2*r-2+1=2*r-1 by omega] at R
    rw [R]
    exact phi_forest_positive hG hj (by omega)

theorem c1_tail_first_graph {G : SimpleGraph V} (hG : G.IsAcyclic)
    {r : ℕ} (hr : 160≤ r) (hm : IsAdmissible G Finset.univ (2*(r : ℤ))) (v : V)
    {i : ℕ} (hi : i=4∨i=14) (hI : (isolatedOn G (outsideClosed G Finset.univ v)).card≤ i) :
    let x : ℚ := if i=4 then 392/1000 else 40/100
    c1D G r v≤ x*c1Sigma G r v := by
  let j := (isolatedOn G (outsideClosed G Finset.univ v)).card
  let y := vertexMomentL G Finset.univ v r X/vertexMomentL G Finset.univ v r 1
  let x : ℚ := if i=4 then 392/1000 else 40/100
  change c1D G r v≤ x*c1Sigma G r v
  obtain ⟨_,hy,hTest⟩ := c1_link_mean_constraints hG (Finset.mem_univ v) (by omega) (Or.inl rfl) hm
  have E : (2*(r : ℚ)-1-(i : ℚ))≤((2*r-1-j : ℕ) : ℚ) := by
    have H : (j : ℚ)≤ i := by exact_mod_cast hI
    rw [cast_sub_max_tail,Nat.cast_sub (by omega),Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
    exact le_max_of_le_left (by linarith)
  have Dlo : ((2*r-1-j : ℕ) : ℚ)≤2*(r : ℚ)-1 := by
    have H : ((2*r-1-j : ℕ) : ℚ)≤((2*r-1 : ℕ) : ℚ) := by exact_mod_cast Nat.sub_le (2*r-1) j
    rw [show ((2*r-1 : ℕ) : ℚ)=2*(r : ℚ)-1 by rw [Nat.cast_sub (by omega),Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]] at H
    exact H
  have e0 : 0≤ c1Epsilon (r-1) := by
    unfold c1Epsilon
    rw [if_neg (by omega : ¬r-1≤1)]
    have R : (160 : ℚ)≤ r := by exact_mod_cast hr
    exact div_nonneg (by norm_num) (by rw [Nat.cast_sub (by omega),Nat.cast_one]; linarith)
  have hh : c1MomentTest (2*r-1) ((2*r-1-j : ℕ) : ℚ) (c1Epsilon (r-1)) y≤(r : ℚ)-1 := by
    rw [Nat.cast_sub (by omega : 1≤2*r),Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,
      Nat.cast_sub (by omega : 1≤ r),Nat.cast_one,c1LinkMean,if_pos rfl] at hTest
    exact hTest
  have L : y<x := c1_first_tail_cap_scalar (by exact_mod_cast hr)
    (by rcases hi with rfl|rfl <;> norm_num) e0 E Dlo
    (by rcases hi with rfl|rfl <;> norm_num [x]) (by simpa [c1LinkMean,y] using hy) hh
    (by rcases hi with rfl|rfl <;> norm_num [x]) (by rcases hi with rfl|rfl <;> norm_num [x])
  have p := c1P_pos hG (by omega) hm
  have raw := (div_le_iff₀ (c1_first_raw_pos hG (by omega) hm v).1).mp L.le
  have G := div_le_div_of_nonneg_right raw p.le
  rw [mul_div_assoc] at G
  exact G

theorem c1_sigma_support_subset_bound {G : SimpleGraph V} (hG : G.IsTree)
    {r : ℕ} (hr : 3≤ r) (hm : IsAdmissible G Finset.univ (2*(r : ℤ)))
    {v : V} (hv : ∀ w, ¬ LeafAt G v w) {b : ℕ} (hb : b≤(c1SupportNeighbors G v).card)
    {Δ : ℚ} (hq : c1Q G r≤1-Δ) :
    c1Sigma G r v≤1-c1Hit b*Δ := by
  have hp := c1P_pos hG.isAcyclic (by omega) hm
  obtain ⟨S,hS,hcard⟩ := Finset.exists_subset_card_eq hb
  have D (w : V) (hw : w∈S) :
      G.Adj v w ∧ (∃ y : V, LeafAt G y w ∧ y≠v) ∧ Δ≤ c1D G r w := by
    obtain ⟨hadj,hSupp⟩ := Finset.mem_inter.mp (hS hw)
    obtain ⟨y,hy⟩ := mem_supportVertices.mp hSupp
    have L := (c1Sigma_le_Q (by omega) hp y).trans hq
    refine ⟨mem_fractionalNeighbors.mp hadj,⟨y,hy,fun h => hv w (h ▸ hy)⟩,?_⟩
    rw [c1_d_leaf_support hp hy]
    linarith only [L]
  have F := c1_normalized_support_hit hG hr hm hp S D
  rw [hcard] at F
  exact F

set_option maxHeartbeats 650000 in
theorem c1_tail_core_D_cap {G : SimpleGraph V} (hG : G.IsTree)
    (hn : 2≤ Fintype.card V) {r : ℕ} (hr : 160≤ r)
    (hm : IsAdmissible G Finset.univ (2*(r : ℤ)))
    (hTwo : ∀ w∈supportVertices G,(leavesAt G Finset.univ w).card≤2)
    {v : V} (hv : ∀ w, ¬ LeafAt G v w)
    (hI : 3≤(isolatedOn G (outsideClosed G Finset.univ v)).card)
    {Δ : ℚ} (hΔ : 1795/10000≤Δ) (hq : c1Q G r≤1-Δ) :
    c1D G r v≤276/1000 := by
  let B := (c1SupportNeighbors G v).card
  have HB : (isolatedOn G (outsideClosed G Finset.univ v)).card≤2*B :=
    c1_isolated_link_le_support_neighbors hG hn v (fun w hw => by
      by_cases h : w∈supportVertices G
      · exact hTwo w h
      · by_contra! h'
        exact h (c1_mem_support_iff_card_pos.mpr (by omega)))
  have hb : 2≤ B := by omega
  have eval (i : ℕ) (H : ℚ) (hi : i≤ B) (hH : 0≤ H)
      (hx : c1D G r v≤ H*c1Sigma G r v) (hK : H*(1-c1Hit i*(1795/10000))≤276/1000) :
      c1D G r v≤276/1000 := by
    have h := c1_sigma_support_subset_bound hG (by omega) hm hv hi hq
    have NN : 0≤ c1Hit i := by
      unfold c1Hit c1Survive
      exact mul_nonneg (by norm_num) (sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num)))
    have V := sub_le_sub_left (mul_le_mul_of_nonneg_left hΔ NN) (1:ℚ)
    exact hx.trans ((mul_le_mul_of_nonneg_left (h.trans V) hH).trans hK)
  have T₂ : (392/1000 : ℚ)*(1-c1Hit 2*(1795/10000))≤276/1000 := by norm_num [c1Hit,c1Survive]
  have T₃ : (40/100 : ℚ)*(1-c1Hit 3*(1795/10000))≤276/1000 := by norm_num [c1Hit,c1Survive]
  have T₈ : (1/2 : ℚ)*(1-c1Hit 8*(1795/10000))≤276/1000 := by norm_num [c1Hit,c1Survive]
  by_cases h₂ : B≤2
  · have K := c1_tail_first_graph hG.isAcyclic hr hm v (Or.inl rfl) (by omega : (isolatedOn G (outsideClosed G Finset.univ v)).card≤4)
    exact eval 2 (392/1000) hb (by norm_num) K T₂
  · by_cases h₇ : B≤7
    · have K := c1_tail_first_graph hG.isAcyclic hr hm v (Or.inr rfl) (by omega : (isolatedOn G (outsideClosed G Finset.univ v)).card≤14)
      exact eval 3 (40/100) (by omega) (by norm_num) K T₃
    · have K := (c1_row_basic_actual_ratios hG.isAcyclic (by omega) hm v).1
      rw [min_eq_right hr,c1RowBasicH,if_pos rfl] at K
      exact eval 8 (1/2) (by omega) (by norm_num) K T₈

theorem c1_tail_adjustment_pointwise {G : SimpleGraph V} (hG : G.IsTree)
    {r : ℕ} (hr : 160≤ r) (hm : IsAdmissible G Finset.univ (2*(r : ℤ)))
    (dCap : ℚ) (v : V) (hdCap : 0≤ dCap) (hd : c1D G r v≤ dCap)
    (hI : 3≤(isolatedOn G (outsideClosed G Finset.univ v)).card)
    (hConst : (23/200 : ℚ)*dCap*(160/159)/((7/4)*(38491/100000))≤475/10000) :
    let R := c1SupportRatio (r : ℚ)
    max (c1D G r v) (c1E G r v/R)-c1D G r v ≤
      (475/10000)/(r : ℚ)*(((isolatedOn G (outsideClosed G Finset.univ v)).card-2 : ℕ) : ℚ) := by
  let I := (isolatedOn G (outsideClosed G Finset.univ v)).card
  let x := c1D G r v
  let y := vertexMomentL G Finset.univ v r (X*X)/vertexMomentL G Finset.univ v r X
  let R := c1SupportRatio (r : ℚ)
  let D : ℚ := (2*r-1-I : ℕ)
  let i : ℚ := (I-2 : ℕ)
  let a : ℚ := (7/4)*((r : ℚ)-1)
  have rq : (160 : ℚ)≤ r := by exact_mod_cast hr
  have rp : (0 : ℚ)<r := by linarith
  have Rlo := (c1R_between_large rq).1
  have Rpos : 0<R := (show (0:ℚ)<38491/100000 by norm_num).trans_le Rlo
  have apos : 0<a := by dsimp [a]; linarith
  have r1 : 0<(r : ℚ)-1 := by linarith
  have x0 : 0≤ x := (c1_normalized_vertex_nonneg hG.isAcyclic (by omega) hm v).2.1
  have i0 : 0≤ i := by dsimp [i]; positivity
  obtain ⟨hy0,hy,hTest⟩ := c1_link_mean_constraints hG.isAcyclic (Finset.mem_univ v)
    (by omega : 4≤ r) (Or.inr rfl : (2:ℕ)=1∨(2:ℕ)=2) hm
  have hD₁ : D≤2*(r : ℚ)-3 := by
    have H : ((2*r-1-I : ℕ) : ℚ)≤((2*r-3 : ℕ) : ℚ) := by exact_mod_cast (show 2*r-1-I≤2*r-3 by omega)
    rw [Nat.cast_sub (by omega : 3≤2*r),Nat.cast_mul,Nat.cast_ofNat,Nat.cast_ofNat] at H
    exact H
  have Ddiff : (2*(r : ℚ)-3)-D≤ i := by
    have K : (2*r-3 : ℕ)≤(2*r-1-I : ℕ)+(I-2 : ℕ) := by omega
    have H : ((2*r-3 : ℕ) : ℚ)≤ D+i := by dsimp only [D,i]; exact_mod_cast K
    rw [Nat.cast_sub (by omega : 3≤2*r),Nat.cast_mul,Nat.cast_ofNat,Nat.cast_ofNat] at H
    linarith only [H]
  have HT : c1MomentTest (2*r-2) D (1/(4*((r : ℚ)-3))) y≤(r : ℚ)-2 := by
    simp only [c1LinkMean,if_neg (by decide : (2:ℕ)≠1),c1Epsilon,if_neg (by omega : ¬r-2≤1)] at hTest
    rw [Nat.cast_sub (by omega : 2≤2*r),Nat.cast_mul,Nat.cast_ofNat,
      Nat.cast_sub (by omega : 2≤ r),Nat.cast_ofNat,
      show (r : ℚ)-2-1=(r : ℚ)-3 by ring] at hTest
    exact hTest
  have D₀ : 0≤ D := by dsimp [D]; positivity
  have E := c1_next_excess_scalar rq D₀ hD₁ hy0 hy HT
  have H : max 0 (y-R)≤(23/200)*i/a := E.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left Ddiff (by norm_num)) apos.le)
  have d_raw := (c1_first_raw_pos hG.isAcyclic (by omega) hm v).2
  have hp := c1P_pos hG.isAcyclic (by omega) hm
  have ex : c1E G r v=y*x := by
    dsimp only [c1E,y,x,c1D]
    rw [← mul_div_assoc,div_mul_cancel₀ _ (ne_of_gt d_raw)]
  have adj : max x (c1E G r v/R)-x=(max 0 (y-R))*x/R := by
    rw [ex]
    by_cases h : y≤ R
    · have h' : y*x/R≤ x := (div_le_iff₀ Rpos).mpr (by simpa only [mul_comm] using mul_le_mul_of_nonneg_right h x0)
      rw [max_eq_left h',sub_self,max_eq_left (sub_nonpos.mpr h),zero_mul,zero_div]
    · have h' : x≤y*x/R := by
        apply (le_div_iff₀ Rpos).mpr
        have E : R*x≤y*x := mul_le_mul_of_nonneg_right (le_of_not_ge h) x0
        simpa only [mul_comm] using E
      rw [max_eq_right h',max_eq_right (sub_nonneg.mpr (le_of_not_ge h)),sub_mul,sub_div,
        mul_comm R x,mul_div_cancel_right₀ _ (ne_of_gt Rpos)]
  have H' := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right H x0) Rpos.le
  have A : (r:ℚ)/((r : ℚ)-1)≤160/159 := by
    apply (div_le_div_iff₀ r1 (by norm_num)).mpr
    linarith only [rq]
  have A0 : 0≤(r:ℚ)/((r : ℚ)-1) := div_nonneg rp.le r1.le
  have N0 : (0:ℚ)≤160/159 := by norm_num
  have X : (23/200)*x*((r:ℚ)/((r : ℚ)-1)) ≤ (23/200)*dCap*(160/159) := by
    have K := mul_le_mul hd A A0 hdCap
    have L := mul_le_mul_of_nonneg_left K (show (0:ℚ)≤23/200 by norm_num)
    linarith only [L]
  have B : (23/200)*x*((r:ℚ)/((r : ℚ)-1))/((7/4)*R)≤475/10000 := by
    refine (div_le_div_of_nonneg_right X (by positivity)).trans ?_
    apply le_trans _ hConst
    apply (div_le_div_iff₀ (by positivity) (by norm_num)).mpr
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left Rlo (by norm_num)) (by positivity)
  have C := mul_le_mul_of_nonneg_right B i0
  have Y : ((23/200)*i/a*x/R)*(r:ℚ)=((23/200)*x*((r:ℚ)/((r : ℚ)-1))/((7/4)*R))*i := by
    dsimp only [a]
    field_simp [Rpos.ne',r1.ne'] <;> ring
  have Z : (23/200)*i/a*x/R≤(475/10000)/(r : ℚ)*i := by
    apply (mul_le_mul_iff_left₀ rp).mp
    have EE : (((475/10000 : ℚ)/(r : ℚ))*i)*(r : ℚ)=(475/10000 : ℚ)*i := by
      rw [mul_right_comm ((475/10000 : ℚ)/(r : ℚ)) i (r : ℚ),div_mul_cancel₀ _ rp.ne']
    rw [Y,EE]
    exact C
  change max x (c1E G r v/R)-x≤(475/10000)/(r : ℚ)*i
  rw [adj]
  exact H'.trans Z

#print axioms c1_tail_adjustment_pointwise
#print axioms c1_tail_core_D_cap

end HTTrees.Exterior
