module

public import HTTrees.C1BasicRatioBounds
public import HTTrees.C1NormalizedMoments
public import HTTrees.C1ClosedBudget

@[expose] public section

namespace HTTrees.Exterior

open ExactCover PowerSeries ForestAnalytic
open scoped PowerSeries

variable {V : Type} [LinearOrder V] [Fintype V]

def c1RowTMax (n : ℕ) : ℚ :=
  if n=160 then c1Rho else
    min c1Rho (c1Bisect (n-1 : ℕ) (2*n-1 : ℕ) (2*n : ℕ) (c1Epsilon (n-1)) 24 0 (1/2))

def c1RowBasicH (n : ℕ) : ℚ := if n=160 then 1/2 else ((n : ℚ)-1)/(2*(n : ℚ)-1)
def c1RowBasicE (n : ℕ) : ℚ := if n=160 then 1/2 else ((n : ℚ)-2)/(2*(n : ℚ)-2)
def c1RowLeafSum3 (n : ℕ) : ℚ :=
  1+(1-c1RowBasicE n)+(if n=160 then 1/4 else (1-c1RowBasicE n)*((n : ℚ)-1)/(2*(n : ℚ)-3))

def c1RowBottom (j : ℕ) : ℚ := (j : ℚ)/1000
def c1RowTop (j : ℕ) : ℚ := c1RowBottom j+1/1000
def c1RowDeltaMin (n j : ℕ) : ℚ := (1/2-c1RowTop j)/(1-c1Rho)-(53/100)/(n : ℚ)

theorem c1RowReplay_interval {n j : ℕ}
    (hn : c1ScalarRowReplay n=true) (hj : 290≤j) (hj' : j≤387) :
    c1IntervalTest n j
      ((List.range (max 40 (2*n))).map (c1ReplayRoot n 1)).toArray
      ((List.range (max 40 (2*n))).map (c1ReplayRoot n 2)).toArray
      (c1RowTMax n)=true := by
  unfold c1ScalarRowReplay at hn
  have E := List.all_eq_true.mp hn (j-290) (List.mem_range.mpr (by omega : j-290<98))
  rw [show 290+(j-290)=j by omega] at E
  have W : (if n == 160 then c1Rho else
    min c1Rho (c1Bisect (n-1 : ℕ) (2*n-1 : ℕ) (2*n : ℕ) (c1Epsilon (n-1)) 24 0 (1/2)))=c1RowTMax n := by
    unfold c1RowTMax
    by_cases h : n=160 <;> simp [h]
  simpa only [c1RowTMax] using E

theorem c1RowReplay_C9 {n j : ℕ}
    (hn : c1ScalarRowReplay n=true) (hj : 290≤j) (hj' : j≤387)
    (ht : c1RowBottom j≤c1RowTMax n)
    (hd : c1RowDeltaMin n j/(1-c1RowDeltaMin n j)-1/(4*((n : ℚ)-1))≤c1RowTop j) :
    1<(1+1/c1RowBasicH n)*c1RowDeltaMin n j+
      c1RowLeafSum3 n*(c1RowBottom j-c1RowBasicE n*c1RowDeltaMin n j) := by
  have E := c1RowReplay_interval hn hj hj'
  unfold c1IntervalTest at E
  dsimp only at E
  have noSkip : ¬(c1RowTMax n<(j : ℚ)/1000 ∨
       (j : ℚ)/1000+1/1000<
          c1RowDeltaMin n j/(1-c1RowDeltaMin n j)-1/(4*((n : ℚ)-1))) :=
    not_or.mpr ⟨not_lt_of_ge ht,not_lt_of_ge hd⟩
  have F := E
  change (if c1RowTMax n<(j : ℚ)/1000 ∨
       (j : ℚ)/1000+1/1000<
          c1RowDeltaMin n j/(1-c1RowDeltaMin n j)-1/(4*((n : ℚ)-1)) then true else _) = true at F
  rw [if_neg noSkip] at F
  have H := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp F).1).1
  by_cases h : n=160
  · subst n
    simpa [c1RowBasicH,c1RowBasicE,c1RowDeltaMin,c1RowLeafSum3,c1RowBottom,c1RowTop] using H
  · simpa [c1RowBasicH,c1RowBasicE,c1RowDeltaMin,c1RowLeafSum3,c1RowBottom,c1RowTop,h,mul_div_assoc] using H

def c1RowLocalH (n k b : ℕ) : ℚ := if b=14 then c1RowBasicH n else c1ReplayRoot n 1 (k*b)
def c1RowLocalE (n k b : ℕ) : ℚ := if b=14 then c1RowBasicE n else c1ReplayRoot n 2 (k*b)
def c1RowLeafArr (n : ℕ) : Array ℚ :=
  #[1,1-c1RowBasicE n,if n=160 then 1/4 else (1-c1RowBasicE n)*((n : ℚ)-1)/(2*(n : ℚ)-3)]

theorem c1RowReplay_C10 {n j k b : ℕ}
    (hn : c1ScalarRowReplay n=true) (hj : 290≤j) (hj' : j≤387)
    (ht : c1RowBottom j≤c1RowTMax n)
    (hd : c1RowDeltaMin n j/(1-c1RowDeltaMin n j)-1/(4*((n : ℚ)-1))≤c1RowTop j)
    (hb : b≤14) (hk : k=3 ∨ (k=2 ∧ 1≤b) ∨ (k=1 ∧ 3≤b)) :
    let d := c1RowDeltaMin n j
    let l := c1RowLeafArr n
    1<(1+1/c1RowLocalH n k b)*d+
      (((List.range (k-1)).map (fun i => l[i]!)).sum)*max d (c1RowBottom j-c1RowLocalE n k b*d)+
        l[k-1]!*c1Hit b*d := by
  have E := c1RowReplay_interval hn hj hj'
  unfold c1IntervalTest at E
  dsimp only at E
  have noSkip : ¬(c1RowTMax n<(j : ℚ)/1000 ∨
       (j : ℚ)/1000+1/1000<
          c1RowDeltaMin n j/(1-c1RowDeltaMin n j)-1/(4*((n : ℚ)-1))) :=
    not_or.mpr ⟨not_lt_of_ge ht,not_lt_of_ge hd⟩
  have F := E
  change (if c1RowTMax n<(j : ℚ)/1000 ∨
       (j : ℚ)/1000+1/1000<
          c1RowDeltaMin n j/(1-c1RowDeltaMin n j)-1/(4*((n : ℚ)-1)) then true else _) = true at F
  rw [if_neg noSkip] at F
  have H := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp F).1).2
  obtain ⟨c,hc,hcb⟩ : ∃ c : ℕ, (k,c)∈[(3,0),(2,1),(1,3)] ∧ c≤b := by
    rcases hk with rfl|⟨rfl,h⟩|⟨rfl,h⟩
    · exact ⟨0,by simp,Nat.zero_le _⟩
    · exact ⟨1,by simp,h⟩
    · exact ⟨3,by simp,h⟩
  have G := List.all_eq_true.mp H (k,c) hc
  try dsimp only at G
  have K := List.all_eq_true.mp G (b-c) (List.mem_range.mpr (by omega : b-c<15-c))
  try dsimp only at K
  rw [show c+(b-c)=b by omega] at K
  have K' := of_decide_eq_true K
  have hkb : k≤3 := by rcases hk with h|⟨h,_⟩|⟨h,_⟩ <;> omega
  by_cases h : b=14
  · subst b
    simpa [c1RowBasicH,c1RowBasicE,c1RowDeltaMin,c1RowLeafArr,c1RowBottom,c1RowTop,
      c1RowLocalH,c1RowLocalE,mul_div_assoc] using K'
  · have hi : k*b<max 40 (2*n) := by
      have hh := Nat.mul_le_mul hkb (show b≤13 by omega)
      exact (lt_of_le_of_lt hh (by decide : 3*13<40)).trans_le (le_max_left _ _)
    have E₀ (a : ℕ) : ((List.range (max 40 (2*n))).map (c1ReplayRoot n a)).toArray[k*b]! =
        c1ReplayRoot n a (k*b) := by
      rw [getElem!_pos]
      · rw [List.getElem_toArray,List.getElem_map,List.getElem_range]
      · simpa using hi
    simp only [if_neg h,E₀] at K'
    simpa [c1RowBasicH,c1RowBasicE,c1RowDeltaMin,c1RowLeafArr,c1RowBottom,c1RowTop,
      c1RowLocalH,c1RowLocalE,h,mul_div_assoc] using K'

#print axioms c1RowReplay_C10

theorem c1T_le_row_tmax {G : SimpleGraph V} (hG : G.IsTree)
    {r : ℕ} (hr : 5≤r) (hm : IsAdmissible G Finset.univ (2*(r : ℤ))) :
    c1T G r≤c1RowTMax (min r 160) := by
  let D : Finset V := Finset.univ
  let H := forestH G D (2*(r : ℤ))
  have hr0 : 0<r := by omega
  have hp := c1P_pos hG.isAcyclic hr0 hm
  have hR : InRange G r := by
    refine ⟨by omega,?_⟩
    intro S hS
    have H := hm S (maximalIn_univ_iff.mpr hS)
    rwa [show (2*(r : ℤ)).toNat=2*r by omega] at H
  have hCard : 4*r≤D.card := by simpa [D] using IsTree_four_mul_le_card hG hR
  have hMain := forest_vertexMean_A hG.isAcyclic D hr hm hCard
  have hY : c1T G r≤c1Rho := by
    unfold c1T c1Rho c1P
    apply (div_le_iff₀ hp).mpr
    rw [pow_two] at hMain
    exact hMain.trans (mul_le_mul_of_nonneg_right (by
      have H : 0≤(35/100 : ℚ)/(r : ℚ) := by positivity
      linarith only [H]) hp.le)
  by_cases h : 160≤r
  · rw [min_eq_right h,c1RowTMax,if_pos rfl]
    exact hY
  · have hm' : CoeffNN H := coeffNN_forestH hG.isAcyclic hm
    have hD : SmoothNN (differentialE (2*(r : ℚ)) H) := by
      apply forest_differential_lower hG.isAcyclic D hm
      have E : (4 : ℚ)*r≤D.card := by exact_mod_cast hCard
      push_cast
      linarith
    have V (f : ℚ⟦X⟧) : momentL G D r (X*f)=phi (r-1) (2*r-1) (f*H) := by
      rw [momentL_eq_phi,mul_assoc]
      have E := phi_X_mul (r-1) (2*r-1) (f*H)
      rw [show r-1+1=r by omega,show 2*r-1+1=2*r by omega] at E
      exact E
    have VP := V 1
    rw [mul_one,one_mul] at VP
    have hp' : 0<phi (r-1) (r-1+r) H := by rwa [show r-1+r=2*r-1 by omega,← VP]
    have F := c1Moment_differential hm' (k:=r-1) (B:=r) (by omega) (by omega) hD hp'
    change c1MomentTest (r-1+r : ℕ) (2*(r : ℚ)) _ _≤_ at F
    rw [show r-1+r=2*r-1 by omega,← VP,← V X] at F
    have FF : c1MomentTest (2*r-1 : ℕ) (2*r : ℕ) (c1Epsilon (r-1)) (c1T G r)≤(r-1 : ℕ) := by
      rw [c1Epsilon,if_neg (by omega : ¬r-1≤1),Nat.cast_mul,Nat.cast_ofNat]
      exact F
    rw [min_eq_left (by omega),c1RowTMax,if_neg (by omega)]
    refine le_min hY ?_
    have hrq : (5 : ℚ)≤r := by exact_mod_cast hr
    have E₀ : ((2*r-1 : ℕ) : ℚ)=2*(r : ℚ)-1 := by rw [Nat.cast_sub (by omega),Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
    have E₁ : ((2*r : ℕ) : ℚ)=2*(r : ℚ) := by norm_num
    have Ee : 0≤c1Epsilon (r-1) := by
      unfold c1Epsilon
      rw [if_neg (by omega : ¬r-1≤1)]
      exact div_nonneg (by norm_num) (by rw [Nat.cast_sub (by omega),Nat.cast_one]; linarith)
    exact c1Bisect_upper (by positivity) (by rw [E₀,E₁]; linarith) Ee FF 24
      (by norm_num) (by norm_num) le_rfl (hY.trans (by norm_num [c1Rho]))

theorem c1_interval_grid_cover {t : ℚ} (h0 : 29/100≤t) (h1 : t≤c1Rho) :
    ∃ j : ℕ, 290≤j ∧ j≤387 ∧ c1RowBottom j≤t ∧ t<c1RowTop j := by
  let L := (Finset.range 388).filter fun j => c1RowBottom j≤t
  have E : 290∈L := Finset.mem_filter.mpr ⟨by decide,by norm_num [c1RowBottom]; exact h0⟩
  let j := L.max' ⟨290,E⟩
  have hj : j∈L := Finset.max'_mem L _
  obtain ⟨hMax,hBot⟩ := Finset.mem_filter.mp hj
  have hJ : j≤387 := by have := Finset.mem_range.mp hMax; omega
  have hMin : 290≤j := Finset.le_max' L 290 E
  refine ⟨j,hMin,hJ,hBot,?_⟩
  by_contra! h
  by_cases hh : j=387
  · rw [hh] at h
    norm_num [c1RowTop,c1RowBottom] at h
    norm_num [c1Rho] at h1
    linarith
  · have E' : j+1∈L := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),by
      have W : c1RowBottom (j+1)=c1RowTop j := by simp only [c1RowBottom,c1RowTop,Nat.cast_succ]; ring
      rw [W]
      exact h⟩
    have H := Finset.le_max' L (j+1) E'
    omega

def c1Delta (r : ℕ) (t : ℚ) : ℚ := (1/2-t)/(1-c1Rho)-(53/100)/(r : ℚ)

theorem c1_grid_no_skip_of_small_star {G : SimpleGraph V} (hG : G.IsTree)
    {r : ℕ} (hr : 5≤r) (hm : IsAdmissible G Finset.univ (2*(r : ℤ)))
    (ha : 29/100≤c1T G r) (hFail : c1Q G r≤1-c1Delta r (c1T G r))
    {j : ℕ} (hj : 290≤j) (hj' : j≤387)
    (ht0 : c1RowBottom j≤c1T G r) (ht1 : c1T G r≤c1RowTop j) :
    let n := min r 160
    (c1RowBottom j≤c1RowTMax n) ∧
    (c1RowDeltaMin n j/(1-c1RowDeltaMin n j)-1/(4*((n : ℚ)-1))≤c1RowTop j) := by
  let n := min r 160
  let d := c1RowDeltaMin n j
  let Δ := c1Delta r (c1T G r)
  have hn : 5≤n := le_min hr (by decide)
  have nr : n≤r := min_le_left _ _
  have hnq : (5 : ℚ)≤n := by exact_mod_cast hn
  have hrq : (5 : ℚ)≤r := by exact_mod_cast hr
  have nrq : (n : ℚ)≤r := by exact_mod_cast nr
  have hP := c1P_pos hG.isAcyclic (by omega) hm
  have hQ : 0<c1Q G r := by
    have E : (0 : ℕ)<maxStar G r := by
      obtain ⟨M,hM⟩ := exists_maximalIn G Finset.univ
      have hc : 2*r≤M.card := by
        have K := hm M hM
        rwa [show (2*(r : ℤ)).toNat=2*r by omega] at K
      obtain ⟨s,hs,hcard⟩ := Finset.exists_subset_card_eq (s:=M) (n:=r) (by omega)
      obtain ⟨v,hv⟩ := Finset.card_pos.mp (hcard ▸ (show 0<r by omega))
      have K : s∈star G r v := mem_star.mpr ⟨hcard,hM.2.1.mono hs,hv⟩
      exact (Finset.card_pos.mpr ⟨s,K⟩).trans_le (Finset.le_sup (f:=fun v => (star G r v).card) (Finset.mem_univ v))
    exact div_pos (by exact_mod_cast E) hP
  have D1 : Δ<1 := by change c1Q G r≤1-Δ at hFail; linarith only [hFail,hQ]
  have Dt : d≤Δ := by
    have E := (div_le_div_iff₀ (show (0:ℚ)<r by linarith) (show (0:ℚ)<n by linarith)).mpr
      (mul_le_mul_of_nonneg_left nrq (show (0:ℚ)≤53/100 by norm_num))
    have F := div_le_div_of_nonneg_right (sub_le_sub_left ht1 (1/2 : ℚ)) (show (0:ℚ)≤1-c1Rho by norm_num [c1Rho])
    dsimp only [d,Δ,c1RowDeltaMin,c1Delta]
    linarith only [F,E]
  have d0 : 0≤d := by
    have H : c1RowTop j≤388/1000 := by
      have E : (j : ℚ)≤387 := by exact_mod_cast hj'
      unfold c1RowTop c1RowBottom
      linarith
    have E := div_le_div_of_nonneg_right (sub_le_sub_left H (1/2 : ℚ)) (show (0:ℚ)≤1-c1Rho by norm_num [c1Rho])
    have F := (div_le_div_iff₀ (show (0:ℚ)<n by linarith) (show (0:ℚ)<5 by norm_num)).mpr
      (mul_le_mul_of_nonneg_left hnq (show (0:ℚ)≤53/100 by norm_num))
    dsimp only [d,c1RowDeltaMin]
    norm_num [c1Rho] at E ⊢
    linarith only [E,F]
  have d1 : d<1 := Dt.trans_lt D1
  have dfrac : d/(1-d)≤Δ/(1-Δ) := by
    apply (div_le_div_iff₀ (sub_pos.mpr d1) (sub_pos.mpr D1)).mpr
    linarith only [Dt]
  have hε : 0≤4/(27*((r : ℚ)-1)) := div_nonneg (by norm_num) (by linarith)
  have eps : 4/(27*((r : ℚ)-1))≤1/(4*((n : ℚ)-1)) := by
    apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
    linarith only [nrq,hnq]
  have hm' : MinRankOn G Finset.univ (2*r) := by
    intro S hS
    have E := hm S hS
    rwa [show (2*(r : ℤ)).toNat=2*r by omega] at E
  have K := c1_support_threshold_of_coarse_Q (t:=c1T G r) (Q:=c1Q G r) (Δ:=Δ) (d0.trans Dt) D1 (by linarith) hε hFail
    (tree_Q_lower hG (by omega) hm')
  change c1RowBottom j≤c1RowTMax n ∧ d/(1-d)-1/(4*((n : ℚ)-1))≤c1RowTop j
  exact ⟨ht0.trans (c1T_le_row_tmax hG hr hm),by linarith only [dfrac,eps,K,ht1]⟩

#print axioms c1_interval_grid_cover
#print axioms c1_grid_no_skip_of_small_star
#print axioms c1RowReplay_C9
#print axioms c1T_le_row_tmax

end HTTrees.Exterior
