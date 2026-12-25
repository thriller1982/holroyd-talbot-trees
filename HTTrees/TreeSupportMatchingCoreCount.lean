module

public import HTTrees.TreeFractionalDomination
public import HTTrees.C1SupportStructure
public import HTTrees.C1SupportMassBudget

@[expose] public section

namespace HTTrees.Exterior

open ExactCover PowerSeries ForestAnalytic

variable {V : Type} [LinearOrder V] [Fintype V]

/-- Every vertex outside a set of paired vertices has two distinct
neighbors. Assign one half to paired vertices and a third elsewhere. -/
theorem tree_core_card_le_three_excess_aux {G : SimpleGraph V} (hG : G.IsTree)
    (root : V) {r : ℕ} (hm : MinRankOn G Finset.univ (2*r)) (A : Finset V)
    (hA : ∀ v∈A, ∃ w∈A, G.Adj v w)
    (hC : ∀ v∉A, ∃ u w, u≠w ∧ G.Adj v u ∧ G.Adj v w) :
    ((Finset.univ \ A).card : ℚ)≤3*((Fintype.card V : ℚ)-4*r) := by
  classical
  let p (v : V) : ℚ := if v∈A then 1/2 else 1/3
  have pLow (v : V) : (1/3:ℚ)≤p v := by unfold p; split <;> norm_num
  have pHigh (v : V) : p v≤(1/2:ℚ) := by unfold p; split <;> norm_num
  have p0 (v : V) : 0≤p v := le_trans (by norm_num) (pLow v)
  have B := tree_fractional_domination_bound hG root hm p p0
    (fun v => (pHigh v).trans (by norm_num)) (fun v w _ => by linarith only [pHigh v,pHigh w])
    (by
      intro v
      by_cases hv : v∈A
      · obtain ⟨w,hw,hvw⟩ := hA v hv
        have S : p w≤∑ z∈fractionalNeighbors G v,p z :=
          Finset.single_le_sum (fun z _ => p0 z) (mem_fractionalNeighbors.mpr hvw)
        have E : p v=1/2 := ite_eq_left hv
        have F : p w=1/2 := ite_eq_left hw
        linarith only [S,E,F]
      · obtain ⟨u,w,ne,hu,hw⟩ := hC v hv
        have D : ({u,w}:Finset V)⊆fractionalNeighbors G v := by
          intro z hz
          simp only [Finset.mem_insert,Finset.mem_singleton] at hz
          rcases hz with rfl|rfl
          · exact mem_fractionalNeighbors.mpr hu
          · exact mem_fractionalNeighbors.mpr hw
        have S := Finset.sum_le_sum_of_subset_of_nonneg (f:=p) D (fun z _ _ => p0 z)
        rw [Finset.sum_insert (by simpa using ne), Finset.sum_singleton] at S
        linarith only [S,pLow v,pLow u,pLow w])
  have E : (∑ v,p v)=(A.card : ℚ)/2+((Finset.univ \ A).card : ℚ)/3 := by
    rw [← Finset.sum_sdiff (Finset.subset_univ A)]
    have L : (∑ v∈A,p v)=(A.card : ℚ)/2 := by
      calc
        _ = ∑ _v∈A,(1/2:ℚ) := Finset.sum_congr rfl fun v hv => ite_eq_left hv
        _ = _ := by simp [div_eq_mul_inv]
    have R : (∑ v∈Finset.univ \ A,p v)=((Finset.univ \ A).card : ℚ)/3 := by
      calc
        _ = ∑ _v∈Finset.univ \ A,(1/3:ℚ) :=
          Finset.sum_congr rfl fun v hv => ite_eq_right (Finset.mem_sdiff.mp hv).2
        _ = _ := by simp [div_eq_mul_inv]
    rw [L,R,add_comm]
  have C : ((Finset.univ \ A).card : ℚ)+A.card=Fintype.card V := by
    exact_mod_cast (show (Finset.univ \ A).card+A.card=Fintype.card V by
      rw [Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _),Finset.card_univ])
  rw [E,Nat.cast_mul] at B
  norm_num at B
  linarith only [B,C]

/-- The factor 3 in the manuscript's core-order estimate is
a real graph bound, not an assumption about the core components. -/
theorem tree_core_card_le_three_excess {G : SimpleGraph V} (hG : G.IsTree)
    (hn : 2≤Fintype.card V) (root : V) {r : ℕ} (hm : MinRankOn G Finset.univ (2*r)) :
    ((Finset.univ \ (supportVertices G ∪ c1TreeLeaves G)).card : ℚ)≤
      3*((Fintype.card V : ℚ)-4*r) := by
  classical
  let _ : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have leaf_characterization (v : V) : v∈c1TreeLeaves G ↔ ∃ w, LeafAt G v w := by
    unfold c1TreeLeaves
    constructor
    · intro h
      obtain ⟨w,_,hw⟩ := Finset.mem_biUnion.mp h
      obtain ⟨_,ha,hu⟩ := mem_leavesAt.mp hw
      exact ⟨w,ha,fun z hz => hu z (Finset.mem_univ _) hz⟩
    · rintro ⟨w,hw⟩
      exact Finset.mem_biUnion.mpr ⟨w,Finset.mem_univ _,
        mem_leavesAt.mpr ⟨Finset.mem_univ _,hw.1,fun z _ => hw.2 z⟩⟩
  apply tree_core_card_le_three_excess_aux hG root hm
  · intro v hv
    rcases Finset.mem_union.mp hv with hv|hv
    · obtain ⟨w,hw⟩ := mem_supportVertices.mp hv
      exact ⟨w,Finset.mem_union_right _ ((leaf_characterization w).mpr ⟨v,hw⟩),hw.1.symm⟩
    · obtain ⟨w,hw⟩ := (leaf_characterization v).mp hv
      exact ⟨w,Finset.mem_union_left _ (mem_supportVertices.mpr ⟨v,hw⟩),hw.1⟩
  · intro v hv
    obtain ⟨u,hu⟩ := hG.connected.preconnected.exists_adj_of_nontrivial v
    have H : ¬ LeafAt G v u := by
      intro J
      exact hv (Finset.mem_union_right _ ((leaf_characterization v).mpr ⟨u,J⟩))
    have R : ¬ ∀ w, G.Adj v w → w=u := fun J => H ⟨hu,J⟩
    push_neg at R
    obtain ⟨w,hw,hne⟩ := R
    exact ⟨u,w,hne.symm,hu,hw⟩

/-- The second fractional assignment in the terminal-support count.
Cores with at least two neighbors in A get zero. A core with no
neighbor in A may be lifted to one if all its neighbors got zero. -/
theorem tree_core_neighbor_imbalance {G : SimpleGraph V} (hG : G.IsTree)
    (root : V) {r : ℕ} (hm : MinRankOn G Finset.univ (2*r)) (A : Finset V)
    (hA : ∀ v∈A, ∃ w∈A, G.Adj v w) :
    let b := fun v => ((fractionalNeighbors G v)∩A).card
    let C₀ := (Finset.univ \ A).filter fun v => b v=0
    let C₂ := (Finset.univ \ A).filter fun v => 2≤b v
    (C₂.card : ℚ)≤C₀.card+(Fintype.card V : ℚ)-4*r := by
  classical
  let b := fun v => ((fractionalNeighbors G v)∩A).card
  let C₀ := (Finset.univ \ A).filter fun v => b v=0
  let C₂ := (Finset.univ \ A).filter fun v => 2≤b v
  let p (v : V) : ℚ := if v∈C₂ then 0 else if ∀ w∈fractionalNeighbors G v,w∈C₂ then 1 else 1/2
  have memb (v : V) : v∈C₂ ↔ v∉A ∧ 2≤b v := by simp [C₂,b]
  have zero (v : V) (hv : v∈C₂) : p v=0 := if_pos hv
  have half (v : V) (hv : v∉C₂) : (1/2:ℚ)≤p v := by
    unfold p
    rw [if_neg hv]
    split <;> norm_num
  have L (v : V) (hv : v∈A) : v∉C₂ := fun h => (memb v).mp h |>.1 hv
  have p0 (v : V) : 0≤p v := by unfold p; split <;> (try split) <;> norm_num
  have p1 (v : V) : p v≤1 := by unfold p; split <;> (try split) <;> norm_num
  have E (v w : V) (hvw : G.Adj v w) : p v+p w≤1 := by
    by_cases C : v∈C₂
    · rw [zero v C,zero_add]; exact p1 w
    by_cases D : w∈C₂
    · rw [zero w D,add_zero]; exact p1 v
    unfold p
    rw [if_neg C,if_neg D,if_neg (fun h => D (h w (mem_fractionalNeighbors.mpr hvw))),
      if_neg (fun h => C (h v (mem_fractionalNeighbors.mpr hvw.symm)))]
    norm_num
  have dom (v : V) : 1≤p v+∑ w∈fractionalNeighbors G v,p w := by
    by_cases C : v∈C₂
    · have h2 := (memb v).mp C |>.2
      obtain ⟨S,hS,hCard⟩ := Finset.exists_subset_card_eq (s:=(fractionalNeighbors G v)∩A) (n:=2) h2
      have F := Finset.sum_le_sum_of_subset_of_nonneg (f:=p) (hS.trans Finset.inter_subset_left) (fun w _ _ => p0 w)
      have H : (∑ _w∈S,(1/2:ℚ))≤∑ w∈S,p w := Finset.sum_le_sum fun w hw => half w (L w (Finset.mem_inter.mp (hS hw)).2)
      simp [hCard] at H
      rw [zero v C,zero_add]
      linarith only [F,H]
    by_cases h : ∀ w∈fractionalNeighbors G v,w∈C₂
    · have E : p v=1 := by simp only [p,if_neg C,if_pos h]
      rw [E]
      exact le_add_of_nonneg_right (Finset.sum_nonneg fun w _ => p0 w)
    push_neg at h
    obtain ⟨w,hw,hn⟩ := h
    have H : p w≤∑ z∈fractionalNeighbors G v,p z := Finset.single_le_sum (fun z _ => p0 z) hw
    linarith only [half v C,half w hn,H]
  have P := tree_fractional_domination_bound hG root hm p p0 p1 E dom
  have point (v : V) : p v≤1/2+(if v∈C₀ then (1/2:ℚ) else 0)-(if v∈C₂ then (1/2:ℚ) else 0) := by
    by_cases hv : v∈C₂
    · rw [zero v hv,if_pos hv]
      split <;> norm_num
    rw [if_neg hv,sub_zero]
    by_cases H : ∀ w∈fractionalNeighbors G v,w∈C₂
    · have ha : v∉A := by
        intro h
        obtain ⟨w,hw,hvw⟩ := hA v h
        exact L w hw (H w (mem_fractionalNeighbors.mpr hvw))
      have B : ((fractionalNeighbors G v)∩A : Finset V)=∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro w hw
        obtain ⟨hn,ha⟩ := Finset.mem_inter.mp hw
        exact L w ha (H w hn)
      have J : v∈C₀ := by simp [C₀,b,ha,B]
      rw [if_pos J]
      norm_num
      exact p1 v
    · rw [show p v=1/2 by simp only [p,if_neg hv,if_neg H]]
      split <;> norm_num
  have M := Finset.sum_le_sum (s:=(Finset.univ : Finset V)) fun v _ => point v
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib] at M
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at M
  rw [← Finset.sum_filter,← Finset.sum_filter] at M
  simp only [Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_const,nsmul_eq_mul] at M
  change (C₂.card : ℚ)≤C₀.card+(Fintype.card V : ℚ)-4*r
  push_cast at P
  linarith only [P,M]

/-- The nonterminal-core exceptions count in M1:
the once-touched core count plus twice the multiply-touched count
is at most four times the excess order. -/
theorem tree_core_exception_count {G : SimpleGraph V} (hG : G.IsTree)
    (root : V) {r : ℕ} (hm : MinRankOn G Finset.univ (2*r)) (A : Finset V)
    (hA : ∀ v∈A, ∃ w∈A, G.Adj v w)
    (hC : ∀ v∉A, ∃ u w, u≠w ∧ G.Adj v u ∧ G.Adj v w) :
    let b := fun v => ((fractionalNeighbors G v)∩A).card
    let C₁ := (Finset.univ \ A).filter fun v => b v=1
    let C₂ := (Finset.univ \ A).filter fun v => 2≤b v
    (C₁.card : ℚ)+2*C₂.card≤4*((Fintype.card V : ℚ)-4*r) := by
  classical
  let b := fun v => ((fractionalNeighbors G v)∩A).card
  let B : Finset V := Finset.univ \ A
  let C₀ := B.filter fun v => b v=0
  let C₁ := B.filter fun v => b v=1
  let C₂ := B.filter fun v => 2≤b v
  have H := tree_core_card_le_three_excess_aux hG root hm A hA hC
  change (B.card : ℚ)≤3*((Fintype.card V : ℚ)-4*r) at H
  have J := tree_core_neighbor_imbalance hG root hm A hA
  change (C₂.card : ℚ)≤C₀.card+(Fintype.card V : ℚ)-4*r at J
  have Z := Finset.card_filter_add_card_filter_not (s:=B) (fun v => b v=0)
  have NZ := Finset.card_filter_add_card_filter_not (s:=B.filter fun v => ¬b v=0) (fun v => b v=1)
  have eq₁ : ((B.filter fun v => ¬b v=0).filter fun v => b v=1)=C₁ := by
    ext v
    simp [C₁]
    omega
  have eq₂ : ((B.filter fun v => ¬b v=0).filter fun v => ¬b v=1)=C₂ := by
    ext v
    simp only [C₂,Finset.mem_filter]
    constructor
    · rintro ⟨⟨hv,h0⟩,h1⟩
      exact ⟨hv,by omega⟩
    · rintro ⟨hv,h2⟩
      exact ⟨⟨hv,by omega⟩,by omega⟩
  rw [eq₁,eq₂] at NZ
  have K : (C₀.card : ℚ)+C₁.card+C₂.card=B.card := by
    exact_mod_cast (show C₀.card+C₁.card+C₂.card=B.card by
      change C₀.card+(B.filter fun v => ¬b v=0).card=B.card at Z
      omega)
  change (C₁.card : ℚ)+2*C₂.card≤4*((Fintype.card V : ℚ)-4*r)
  linarith only [H,J,K]

/-- The total marginal assigned to a core component of order k. -/
def matchingCoreMass (k : ℕ) : ℚ := if k≤1 then 0 else if k=2 then 1/2 else (k:ℚ)/3

theorem matching_core_mass_component {k : ℕ} (hk : 0<k) :
    matchingCoreMass k+1≤2*((k:ℚ)-2*matchingCoreMass k) := by
  unfold matchingCoreMass
  split
  · have K : k=1 := by omega
    norm_num [K]
  · split
    · have K : k=2 := by assumption
      rw [K]
      norm_num
    · have K : (3:ℚ)≤k := by exact_mod_cast (show 3≤k by omega)
      linarith only [K]

theorem matching_core_mass_total {ι : Type*} (C : Finset ι) (k : ι → ℕ)
    (hk : ∀ i∈C, 0<k i) :
    (C.card : ℚ)+(∑ i∈C,matchingCoreMass (k i))≤
      2*((∑ i∈C,(k i:ℚ))-2*(∑ i∈C,matchingCoreMass (k i))) := by
  have W : (∑ i∈C,2*((k i:ℚ)-2*matchingCoreMass (k i))) =
      2*((∑ i∈C,(k i:ℚ))-2*(∑ i∈C,matchingCoreMass (k i))) := by
    rw [← Finset.mul_sum,Finset.sum_sub_distrib,Finset.mul_sum]
  have F := Finset.sum_le_sum (s:=C) (fun i hi => matching_core_mass_component (hk i hi))
  rw [Finset.sum_add_distrib,Finset.sum_const,W] at F
  simpa [nsmul_eq_mul,add_comm] using F

/-- Scalar assembly for M3. The graph budget at the component level
and the leaf/parent incidence count imply the terminal-support count. -/
theorem matching_terminal_count_of_incidence {r s D₂ L ξ z m edges : ℚ}
    (hRank : 2*r≤s+D₂/2+m) (hCore : z+m≤2*ξ)
    (hTerminal : s-D₂-z+1-2*edges≤L) :
    2*r-2*ξ+1-2*edges≤L+3/2*D₂ := by linarith only [hRank,hCore,hTerminal]

#print axioms tree_core_card_le_three_excess
#print axioms tree_core_neighbor_imbalance
#print axioms tree_core_exception_count
#print axioms matching_core_mass_total
#print axioms matching_terminal_count_of_incidence

end HTTrees.Exterior
