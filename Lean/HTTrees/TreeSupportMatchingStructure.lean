module

public import HTTrees.TreeSupportMatchingRatios
public import HTTrees.TreeSupportMatchingScalar
public import HTTrees.C1SupportStructure
public import HTTrees.C1IsolateCounts
public import HTTrees.C1GridGraphAdapters
public import HTTrees.ForestThreeIsolatesBound

@[expose] public section

namespace HTTrees.Exterior

open ExactCover PowerSeries ForestAnalytic
open scoped PowerSeries

set_option maxHeartbeats 1500000

variable {V : Type} [LinearOrder V] [Fintype V]

/-- Initial restrictions in M1 before applying the three sharper
support link rows. -/
theorem matching_support_initial_caps
    {G : SimpleGraph V} (hG : G.IsTree) {r : ℕ} (hr : 62≤r)
    (hm : IsAdmissible G Finset.univ (2*(r : ℤ))) {δ : ℚ}
    (hδ : (17745/100000:ℚ)<δ) (hQ : c1Q G r≤1-δ) :
    (∀ v, (leavesAt G Finset.univ v).card≤3) ∧
    (∀ v∈supportVertices G, (c1SupportNeighbors G v).card≤5) ∧
    (∀ v∈supportVertices G, (isolatedOn G (outsideClosed G Finset.univ v)).card≤15) := by
  classical
  have p := c1P_pos hG.isAcyclic (by omega : 0<r) hm
  have hnn : 3≤Fintype.card V := by
    have H : MinRankOn G Finset.univ (2*r) := by
      change MinRankOn G Finset.univ (2*(r:ℤ)).toNat at hm
      simpa only [show (2*(r:ℤ)).toNat=2*r by omega] using hm
    have J := H.le_domain_card
    simp only [Finset.card_univ] at J
    omega
  have star (v : V) : c1Sigma G r v≤1-δ := (c1Sigma_le_Q (by omega) p v).trans hQ
  have hSupp (v : V) (hv : v∈supportVertices G) : δ≤c1D G r v := by
    obtain ⟨y,hy⟩ := mem_supportVertices.mp hv
    rw [c1_d_leaf_support p hy]
    linarith only [star y]
  have L (v : V) : (leavesAt G Finset.univ v).card≤3 := by
    apply leavesAt_card_le_three hG.isAcyclic (by omega) hm p _ (Finset.mem_univ v)
    intro w _
    apply (div_lt_iff₀ p).mp
    show c1Sigma G r w<(823/1000)
    linarith only [star w,hδ]
  have B (v : V) (hv : v∈supportVertices G) : (c1SupportNeighbors G v).card≤5 := by
    by_contra! h
    obtain ⟨S,hS,hSix⟩ := Finset.exists_subset_card_eq (s:=c1SupportNeighbors G v) (n:=6) (by omega)
    have hData (w : V) (hw : w∈S) :
        G.Adj v w ∧ (∃ y, LeafAt G y w ∧ y≠v) ∧ δ*c1P G r≤vertexMomentL G Finset.univ w r X := by
      obtain ⟨a,b⟩ := Finset.mem_inter.mp (hS hw)
      obtain ⟨y,hy⟩ := mem_supportVertices.mp b
      exact ⟨mem_fractionalNeighbors.mp a,⟨y,hy,fun e => c1_support_not_leaf hG hnn hv (e ▸ hy)⟩,
        (le_div_iff₀ p).mp (hSupp w b)⟩
    obtain ⟨y,hy⟩ := mem_supportVertices.mp hv
    have HNS : y∉S := fun hyS => c1_support_not_leaf hG hnn (Finset.mem_inter.mp (hS hyS)).2 hy
    have M := c1_support_leaf_hit_budget hG hy (by omega) hm ∅ S (by simp) HNS (by simp)
      (by simp) 0 (δ*c1P G r) (by simp) hData
    rw [hSix] at M
    have E : (3*(1-(2/3:ℚ)^6)*δ)*c1P G r≤(1-c1Sigma G r v-c1D G r v)*c1P G r := by
      rw [mul_assoc,sub_mul,sub_mul,one_mul]
      unfold c1Sigma c1D
      rw [div_mul_cancel₀ _ p.ne',div_mul_cancel₀ _ p.ne']
      simpa [c1LeafFactorSum,c1LeafFactor] using M
    have H := (mul_le_mul_iff_left₀ p).mp E
    have D := div_le_div_of_nonneg_right
      (forest_link_first_moment_le_half hG.isAcyclic (Finset.mem_univ v) (by omega) hm) p.le
    rw [mul_div_assoc] at D
    change 2*c1D G r v≤c1Sigma G r v at D
    norm_num at H
    linarith only [H,D,hSupp v hv,hδ]
  refine ⟨L,B,fun v hv => ?_⟩
  have H := c1_isolated_link_le_support_neighbors hG (by omega) v (fun w _ => L w)
  change _ ≤ 3*(c1SupportNeighbors G v).card at H
  have T := B v hv
  omega

private theorem matching_first_leaf_factor {r : ℕ} (hr : 62≤r) :
    (1/2:ℚ)≤c1LeafFactor r 1 := by
  have H : (62:ℚ)≤r := by exact_mod_cast hr
  norm_num [c1LeafFactor, Nat.cast_sub (show 2≤r by omega)]
  have U : ((r:ℚ)-2)/(2*r-2)≤1/2 := (div_le_iff₀ (by linarith)).mpr (by linarith)
  linarith only [U]

private theorem matching_local_support_subset
    {G : SimpleGraph V} (hG : G.IsTree) {r : ℕ} (hr : 62≤r)
    (hm : IsAdmissible G Finset.univ (2*(r : ℤ))) {δ H E : ℚ}
    (hQ : c1Q G r≤1-δ) {v : V} (hv : v∈supportVertices G)
    {k b : ℕ} (hk : k≤2) (hk' : k+1≤(leavesAt G Finset.univ v).card)
    (hb : b≤(c1SupportNeighbors G v).card)
    (Hpos : 0<H) (hd : c1D G r v≤H*c1Sigma G r v) (he : c1E G r v≤E*c1D G r v)
    (hM : 0≤1+1/H-c1LeafFactorSum r k*E) :
    (1+1/H)*δ+c1LeafFactorSum r k*max δ (c1T G r-E*δ)+
      c1LeafFactor r k*(3*(1-(2/3 : ℚ)^b)*δ)≤1 := by
  classical
  have p := c1P_pos hG.isAcyclic (by omega : 0<r) hm
  have hnn : 3≤Fintype.card V := by
    have H : MinRankOn G Finset.univ (2*r) := by
      change MinRankOn G Finset.univ (2*(r:ℤ)).toNat at hm
      simpa only [show (2*(r:ℤ)).toNat=2*r by omega] using hm
    have J := H.le_domain_card
    simp only [Finset.card_univ] at J
    omega
  have hSupp (v : V) (hv : v∈supportVertices G) : δ≤c1D G r v := by
    obtain ⟨y,hy⟩ := mem_supportVertices.mp hv
    have s := (c1Sigma_le_Q (by omega) p y).trans hQ
    rw [c1_d_leaf_support p hy]
    linarith only [s]
  obtain ⟨y,hy⟩ := mem_supportVertices.mp hv
  have hy' : y∈leavesAt G Finset.univ v := mem_leavesAt.mpr ⟨Finset.mem_univ _,hy.1,fun u _ => hy.2 u⟩
  obtain ⟨L,hL,hLC⟩ := Finset.exists_subset_card_eq (s:=(leavesAt G Finset.univ v).erase y)
      (n:=k) (by rw [Finset.card_erase_of_mem hy']; omega)
  obtain ⟨B,hB,hBC⟩ := Finset.exists_subset_card_eq hb
  have hLeaf (w : V) (hw : w∈L) : LeafAt G w v := by
    obtain ⟨_,ha,hU⟩ := mem_leavesAt.mp (Finset.mem_erase.mp (hL hw)).2
    exact ⟨ha,fun z hz => hU z (Finset.mem_univ _) hz⟩
  have yes (u : V) (hu : u∈B) := Finset.mem_inter.mp (hB hu)
  have hData (u : V) (hu : u∈B) :
      G.Adj v u ∧ (∃ z : V, LeafAt G z u ∧ z ≠ v) ∧ δ≤c1D G r u := by
    obtain ⟨z,hz⟩ := mem_supportVertices.mp (yes u hu).2
    exact ⟨mem_fractionalNeighbors.mp (yes u hu).1,
      ⟨z,hz,fun h => c1_support_not_leaf hG hnn hv (h ▸ hz)⟩,hSupp u (yes u hu).2⟩
  have disj : Disjoint L B := Finset.disjoint_left.mpr
    fun u hu huv => c1_support_not_leaf hG hnn (yes u huv).2 (hLeaf u hu)
  have K := c1_support_local_C10 hG hy (by omega) hm L B
    (fun h => (Finset.mem_erase.mp (hL h)).1 rfl)
    (fun h => c1_support_not_leaf hG hnn (yes y h).2 hy) disj (by omega)
    hLeaf hData Hpos hd he (hSupp v hv) (show 0≤1+1/H-c1LeafFactorSum r L.card*E by rwa [hLC])
  rwa [hLC,hBC] at K

theorem matching_support_sharp_caps
    {G : SimpleGraph V} (hG : G.IsTree) {r : ℕ} (hr : 62≤r)
    (hm : IsAdmissible G Finset.univ (2*(r : ℤ))) {δ : ℚ}
    (hδ : (17745/100000:ℚ)<δ) (hδ' : δ≤22545/100000)
    (hQ : c1Q G r≤1-δ) (ht : (362/1000:ℚ)≤c1T G r) :
    (∀ v, (leavesAt G Finset.univ v).card≤2) ∧
    (∀ v∈supportVertices G, (leavesAt G Finset.univ v).card=2 → (c1SupportNeighbors G v).card=0) ∧
    (∀ v∈supportVertices G, (c1SupportNeighbors G v).card≤3) ∧
    (∀ v∈supportVertices G, (1989/10000:ℚ)<δ → (c1SupportNeighbors G v).card≤1) := by
  classical
  have hnn : 2≤Fintype.card V := by
    have H : MinRankOn G Finset.univ (2*r) := by
      change MinRankOn G Finset.univ (2*(r:ℤ)).toNat at hm
      simpa only [show (2*(r:ℤ)).toNat=2*r by omega] using hm
    have J := H.le_domain_card
    simp only [Finset.card_univ] at J
    omega
  obtain ⟨L,B,I⟩ := matching_support_initial_caps hG hr hm hδ hQ
  have hFactor := matching_first_leaf_factor hr
  have fs : c1LeafFactorSum r 2=1+c1LeafFactor r 1 := by
    norm_num [c1LeafFactorSum,Finset.sum_range_succ,c1LeafFactor]
  have fs1 : c1LeafFactorSum r 1=1 := by norm_num [c1LeafFactorSum,Finset.sum_range_succ,c1LeafFactor]
  have atMost2 (v : V) : (leavesAt G Finset.univ v).card≤2 := by
    by_contra! h
    obtain ⟨y,hy⟩ := Finset.card_pos.mp (by omega : 0<(leavesAt G Finset.univ v).card)
    obtain ⟨_,ha,hU⟩ := mem_leavesAt.mp hy
    have hv : v∈supportVertices G := mem_supportVertices.mpr ⟨y,ha,fun z => hU z (Finset.mem_univ _)⟩
    have d := matching_weights_ratio_bound hG.isAcyclic hr hm (I v hv)
      (j:=1) (x:=41/100) (Or.inl ⟨rfl,Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩))⟩)
    have e := matching_weights_ratio_bound hG.isAcyclic hr hm (I v hv)
      (j:=2) (x:=41/100) (Or.inr ⟨rfl,Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩))⟩)
    simp only [ite_eq_left (show (1:ℕ)=1 by rfl),ite_eq_right (by decide : ¬(2:ℕ)=1)] at d e
    have F := c1_leaf_factor_sum_le (by omega : 5≤r) 2
    have F' : c1LeafFactorSum r 2≤(2:ℚ) := by simpa using F
    have K := matching_local_support_subset hG hr hm hQ hv (k:=2) (b:=0) (by omega) (by omega) (by omega)
      (H:=41/100) (E:=41/100) (by norm_num) d.le e.le (by norm_num <;> linarith only [F'])
    norm_num at K
    have pos : 0≤c1T G r-(41/100)*δ := by linarith
    have T := mul_le_mul (show (3/2:ℚ)≤c1LeafFactorSum r 2 by rw [fs]; linarith)
      (le_max_right δ (c1T G r-(41/100)*δ)) pos (by rw [fs]; linarith)
    linarith only [ht,hδ,K,T]
  have I10 (v : V) (hv : v∈supportVertices G) :
      (isolatedOn G (outsideClosed G Finset.univ v)).card≤10 := by
    have H := c1_isolated_link_le_support_neighbors hG hnn v (fun w _ => atMost2 w)
    change _ ≤ 2*(c1SupportNeighbors G v).card at H
    have T := B v hv
    omega
  have notwo (v : V) (hv : v∈supportVertices G) (hk : (leavesAt G Finset.univ v).card=2) :
      (c1SupportNeighbors G v).card=0 := by
    by_contra! h
    have d := matching_weights_ratio_bound hG.isAcyclic hr hm (I10 v hv)
      (j:=1) (x:=40/100) (Or.inl ⟨rfl,Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl,rfl⟩)))⟩)
    have e := matching_weights_ratio_bound hG.isAcyclic hr hm (I10 v hv)
      (j:=2) (x:=40/100) (Or.inr ⟨rfl,Or.inr (Or.inl ⟨rfl,rfl⟩)⟩)
    simp only [ite_eq_left (show (1:ℕ)=1 by rfl),ite_eq_right (by decide : ¬(2:ℕ)=1)] at d e
    have K := matching_local_support_subset hG hr hm hQ hv (k:=1) (b:=1) (by omega) (by omega) (by omega)
      (H:=40/100) (E:=40/100) (by norm_num) d.le e.le (by rw [fs1]; norm_num)
    rw [fs1] at K
    norm_num at K
    have F := mul_le_mul_of_nonneg_right hFactor (show 0≤δ by linarith)
    have m := le_max_right δ (c1T G r-(40/100)*δ)
    linarith only [K,F,m,hδ,ht]
  have onlyOne (v w : V) (hv : v∈supportVertices G) (hw : w∈fractionalNeighbors G v) :
      (leavesAt G Finset.univ w).card≤1 := by
    by_contra! h
    have E : (leavesAt G Finset.univ w).card=2 := by have H := atMost2 w; omega
    obtain ⟨y,hy⟩ := Finset.card_pos.mp (by omega : 0<(leavesAt G Finset.univ w).card)
    obtain ⟨_,ha,hU⟩ := mem_leavesAt.mp hy
    have ws : w∈supportVertices G := mem_supportVertices.mpr ⟨y,ha,fun z => hU z (Finset.mem_univ _)⟩
    have V : v∈c1SupportNeighbors G w := Finset.mem_inter.mpr
      ⟨mem_fractionalNeighbors.mpr (mem_fractionalNeighbors.mp hw).symm,hv⟩
    have C := Finset.card_pos.mpr ⟨v,V⟩
    have N := notwo w ws E
    omega
  have I5 (v : V) (hv : v∈supportVertices G) :
      (isolatedOn G (outsideClosed G Finset.univ v)).card≤5 := by
    have J := c1_isolated_link_le_support_neighbors hG hnn v (fun w hw => onlyOne v w hv hw)
    change _ ≤ 1*(c1SupportNeighbors G v).card at J
    have T := B v hv
    omega
  have oneTest (v : V) (hv : v∈supportVertices G) (b : ℕ) (hb : b≤(c1SupportNeighbors G v).card) :
      (1+1/(40/100:ℚ))*δ+(3*(1-(2/3:ℚ)^b)*δ)≤1 := by
    obtain ⟨y,hy⟩ := mem_supportVertices.mp hv
    have yL : y∈leavesAt G Finset.univ v := mem_leavesAt.mpr ⟨Finset.mem_univ _,hy.1,fun u _ => hy.2 u⟩
    have d := matching_weights_ratio_bound hG.isAcyclic hr hm (i:=9) ((I5 v hv).trans (by omega))
      (j:=1) (x:=40/100) (Or.inl ⟨rfl,Or.inr (Or.inl ⟨rfl,rfl⟩)⟩)
    have e := matching_weights_ratio_bound hG.isAcyclic hr hm (i:=9) ((I5 v hv).trans (by omega))
      (j:=2) (x:=38766/100000) (Or.inr ⟨rfl,Or.inl ⟨rfl,rfl⟩⟩)
    simp only [ite_eq_left (show (1:ℕ)=1 by rfl),ite_eq_right (by decide : ¬(2:ℕ)=1)] at d e
    have K := matching_local_support_subset hG hr hm hQ hv (k:=0) (b:=b) (by omega)
      (Finset.card_pos.mpr ⟨y,yL⟩) hb
      (H:=40/100) (E:=38766/100000) (by norm_num) d.le e.le (by norm_num [c1LeafFactorSum])
    simpa [c1LeafFactorSum,c1LeafFactor] using K
  refine ⟨atMost2,notwo,?_,?_⟩
  · intro v hv
    by_contra! h
    have K := oneTest v hv 4 (by omega)
    norm_num at K
    linarith only [K,hδ]
  · intro v hv hD
    by_contra! h
    have K := oneTest v hv 2 (by omega)
    norm_num at K
    linarith only [K,hD]

#print axioms matching_support_initial_caps
#print axioms matching_support_sharp_caps

end HTTrees.Exterior
