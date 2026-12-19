module

public import HTTrees.C1SupportHitBudget
public import HTTrees.C1IsolateSurvival
public import HTTrees.C1SupportMassBudget

@[expose] public section

namespace HTTrees.Exterior

open ExactCover PowerSeries ForestAnalytic
open scoped PowerSeries

variable {V : Type} [LinearOrder V] [Fintype V]

def c1LeafFactor (r i : ℕ) : ℚ :=
  if i=0 then 1 else if i=1 then 1-(r-2 : ℕ)/(2*(r : ℚ)-2)
  else (1-(r-2 : ℕ)/(2*(r : ℚ)-2))*(1-(r-2 : ℕ)/(2*(r : ℚ)-3))

def c1LeafFactorSum (r i : ℕ) : ℚ := ∑ j ∈ Finset.range i,c1LeafFactor r j

theorem c1LeafFactor_nonneg {r : ℕ} (hr : 3≤r) (i : ℕ) : 0≤c1LeafFactor r i := by
  have H : (3 : ℚ)≤r := by exact_mod_cast hr
  have h₁ : 0≤1-(r-2 : ℕ)/(2*(r : ℚ)-2) := by
    apply sub_nonneg.mpr
    apply (div_le_iff₀ (show 0<2*(r : ℚ)-2 by linarith)).mpr
    rw [one_mul,Nat.cast_sub (by omega : 2≤r),Nat.cast_ofNat]
    linarith
  have h₂ : 0≤1-(r-2 : ℕ)/(2*(r : ℚ)-3) := by
    apply sub_nonneg.mpr
    apply (div_le_iff₀ (show 0<2*(r : ℚ)-3 by linarith)).mpr
    rw [one_mul,Nat.cast_sub (by omega : 2≤r),Nat.cast_ofNat]
    linarith
  unfold c1LeafFactor
  split
  · norm_num
  · split
    · exact h₁
    · exact mul_nonneg h₁ h₂

private theorem domainMoment_X_shift (G : SimpleGraph V) (D : Finset V) (k : ℕ) :
    domainMoment G D (k+1) X=coeff k (independenceSeries G D (X : ℚ⟦X⟧)*geom (-1)) := by
  rw [domainMoment,momentSubst_X,ForestAnalytic.toZ,mul_left_comm,coeff_succ_X_mul]

theorem c1_two_isolates_domain_factor {G : SimpleGraph V} (hG : G.IsAcyclic)
    {D L : Finset V} {r : ℕ} (hr : 3≤r) (hL : L.card≤2)
    (hIso : ∀ w∈L,w∈isolatedOn G D)
    (hm : IsAdmissible G D (2*(r : ℤ)-1)) :
    c1LeafFactor r L.card * domainMoment G D (r-1) X≤domainMoment G (D \ L) (r-1) X := by
  classical
  have hm₀ : IsAdmissible G D ((2*r-1 : ℕ) : ℤ) := by
    rwa [show ((2*r-1 : ℕ) : ℤ)=2*(r : ℤ)-1 by omega]
  have estimate {E : Finset V} {v : V} {m : ℕ} (hE : IsAdmissible G E m)
      (hk : r-2+1≤m) (hv : v∈isolatedOn G E) :
      (1-(r-2 : ℕ)/((m-1 : ℕ) : ℚ))*domainMoment G E (r-1) X≤
        domainMoment G (E.erase v) (r-1) X := by
    obtain ⟨hV,hI⟩ := mem_isolatedOn.mp hv
    have H := c1_isolate_survival hG hV hI (k:=r-2) (m:=m) (s:=1) (by omega) hk hE
    rw [pow_one] at H
    rw [← show r-2+1=r-1 by omega,domainMoment_X_shift,domainMoment_X_shift]
    exact H
  rcases Nat.eq_zero_or_pos L.card with hc|hc
  · have E := Finset.card_eq_zero.mp hc
    simp [E,c1LeafFactor,Finset.sdiff_empty]
  · obtain ⟨v,hv⟩ := Finset.card_pos.mp hc
    have V := estimate (m:=2*r-1) hm₀ (by omega) (hIso v hv)
    rw [show ((2*r-1-1 : ℕ) : ℚ)=2*(r : ℚ)-2 by
      rw [show 2*r-1-1=2*r-2 by omega,Nat.cast_sub (by omega),Nat.cast_mul,Nat.cast_ofNat]] at V
    by_cases hOne : L.card=1
    · obtain ⟨w,hw⟩ := Finset.card_eq_one.mp hOne
      have E : v=w := by simpa [hw] using hv
      subst w
      rw [hOne,c1LeafFactor,if_neg (by decide : (1:ℕ)≠0),if_pos rfl,
        show D \ L=D.erase v by rw [hw,Finset.sdiff_singleton_eq_erase]]
      exact V
    · have hTwo : L.card=2 := by omega
      obtain ⟨w,hw⟩ := Finset.card_pos.mp (show 0<(L.erase v).card by rw [Finset.card_erase_of_mem hv]; omega)
      obtain ⟨hwv,hwL⟩ := Finset.mem_erase.mp hw
      have El : L={v,w} := by
        symm
        apply Finset.eq_of_subset_of_card_le (Finset.insert_subset_iff.mpr ⟨hv,by simpa using hwL⟩)
        rw [Finset.card_insert_of_notMem (by simpa using hwv.symm),Finset.card_singleton,hTwo]
      have Eh : D \ L=(D.erase v).erase w := by ext x; simp [El,and_assoc,and_left_comm,and_comm]
      have hm' : IsAdmissible G (D.erase v) ((2*r-2 : ℕ) : ℤ) := by
        rw [show ((2*r-2 : ℕ) : ℤ)=2*(r : ℤ)-1-1 by omega]
        exact hm.erase v
      have W : w∈isolatedOn G (D.erase v) := by
        obtain ⟨hm,hiso⟩ := mem_isolatedOn.mp (hIso w hwL)
        exact mem_isolatedOn.mpr ⟨Finset.mem_erase.mpr ⟨hwv,hm⟩,
          fun x hx => hiso x (Finset.mem_erase.mp hx).2⟩
      have T := estimate (m:=2*r-2) hm' (by omega) W
      rw [show ((2*r-2-1 : ℕ) : ℚ)=2*(r : ℚ)-3 by
        rw [show 2*r-2-1=2*r-3 by omega,Nat.cast_sub (by omega),Nat.cast_mul,Nat.cast_ofNat,Nat.cast_ofNat]] at T
      have hR : (0 : ℚ)≤1-(r-2 : ℕ)/(2*(r : ℚ)-3) := by
        have R : (3 : ℚ)≤r := by exact_mod_cast hr
        apply sub_nonneg.mpr
        apply (div_le_iff₀ (show 0<2*(r : ℚ)-3 by linarith)).mpr
        rw [one_mul,Nat.cast_sub (by omega : 2≤r),Nat.cast_ofNat]
        linarith
      have Z := (mul_le_mul_of_nonneg_left V hR).trans T
      rw [hTwo,c1LeafFactor,if_neg (by decide : (2:ℕ)≠0),if_neg (by decide : (2:ℕ)≠1),Eh]
      convert Z using 1 <;> ring

/-- Counting hits away from a designated leaf leaves its support
budget intact: the leaf is free throughout these choices. -/
theorem c1_support_hit_without_leaf {G : SimpleGraph V} {v y : V}
    (hy : LeafAt G y v) {S : Finset V} (hS : ∀ u∈S, G.Adj v u) (hyS : y∉S)
    {r : ℕ} (hr : 0<r) :
    neighborHitValue G v r S ≤ c1P G r - vertexMomentL G Finset.univ v r 1 -
      vertexMomentL G Finset.univ v r X := by
  let H := (Finset.univ : Finset V).erase v
  let H₀ := H.erase y
  let J := outsideClosed G Finset.univ v
  have hyH : y∈H := Finset.mem_erase.mpr ⟨hy.1.ne,Finset.mem_univ _⟩
  have hY (w : V) (hw : w∈H) : ¬ G.Adj y w :=
    fun h => (Finset.mem_erase.mp hw).1 (hy.2 w h)
  have hyR : y∈H \ S := Finset.mem_sdiff.mpr ⟨hyH,hyS⟩
  have Z (D : Finset V) (hyD : y∈D) (hD : D⊆H) :
      domainMoment G D r X = coeff (r-1) (independenceSeries G (D.erase y) (X : ℚ⟦X⟧)) := by
    rw [domainMoment,momentSubst_X,independenceSeries_isolated G D hyD (fun z hz => hY z (hD hz)),
      show (1+X)*independenceSeries G (D.erase y) X*ForestAnalytic.toZ=
        ((1+X)*ForestAnalytic.toZ)*independenceSeries G (D.erase y) X by ring,
      toZ_cancel,← show r-1+1=r by omega,coeff_succ_X_mul,Nat.add_sub_cancel]
  have hyL : y∈leavesAt G Finset.univ v := mem_leavesAt.mpr ⟨Finset.mem_univ _,hy.1,fun z _ => hy.2 z⟩
  have P := forest_leaf_star_eq hyL (Finset.mem_univ v) r
  have Q : vertexMomentL G Finset.univ y r 1 =
      coeff (r-1) (independenceSeries G H₀ (X : ℚ⟦X⟧)) := by
    rw [vertexMomentL_eq_domainMoment G Finset.univ y hr 1,outsideClosed_of_leaf hyL,
      domainMoment,map_one,mul_one]
  rw [Q] at P
  have L : J⊆(H \ S).erase y := by
    intro w hw
    obtain ⟨hwD,hwne,hwno⟩ := mem_outsideClosed.mp hw
    exact Finset.mem_erase.mpr ⟨fun h => hwno (h.symm ▸ hy.1.symm),
      Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hwne,hwD⟩,fun h => hwno (hS w h)⟩⟩
  have E : coeff (r-1) (independenceSeries G J (X : ℚ⟦X⟧))≤
      coeff (r-1) (independenceSeries G ((H \ S).erase y) X) := coeff_independenceSeries_mono L (r-1)
  have J₀ : vertexMomentL G Finset.univ v r 1 =
      coeff (r-1) (independenceSeries G J (X : ℚ⟦X⟧)) := by
    rw [vertexMomentL_eq_domainMoment G Finset.univ v hr 1,domainMoment,map_one,mul_one]
  rw [neighborHitValue,Z H hyH (fun _ h => h),Z (H \ S) hyR Finset.sdiff_subset,J₀]
  change _≤momentL G Finset.univ r X-_-_
  linarith only [P,E]

private theorem same_neighbors_nonadj {G : SimpleGraph V} (hG : G.IsTree)
    {v w y : V} (hw : G.Adj v w) (hy : G.Adj v y) : ¬ G.Adj w y := by
  intro h
  rcases hG.dist_eq_dist_add_one_of_adj v h with E|E <;>
    simp [SimpleGraph.dist_eq_one_iff_adj.mpr hw,SimpleGraph.dist_eq_one_iff_adj.mpr hy] at E

theorem c1_branch_after_leaves_and_supports {G : SimpleGraph V} (hG : G.IsTree)
    {v w : V} (hw : G.Adj v w) {r : ℕ} (hr : 3≤r)
    (hm : IsAdmissible G Finset.univ (2*(r : ℤ))) {L B : Finset V}
    (hL : L.card≤2) (hLeaf : ∀ y∈L, LeafAt G y v)
    (hB : ∀ u∈B, G.Adj v u ∧ u≠w ∧ ∃ y : V, LeafAt G y u ∧ y≠v)
    (hLB : Disjoint L B) (hwL : w∉L) :
    c1LeafFactor r L.card * ((2/3 : ℚ)^B.card * vertexMomentL G Finset.univ w r X)≤
      domainMoment G (outsideClosed G Finset.univ w \ (L∪B)) (r-1) X := by
  let J := outsideClosed G Finset.univ w
  let H := J \ B
  obtain ⟨hH,hV⟩ := tree_support_prefix_survival hG hw hr hm B hB
  have K : ∀ y∈L, y∈isolatedOn G H := by
    intro y hy
    have HLeaf := hLeaf y hy
    have hJ : y∈J := mem_outsideClosed.mpr ⟨Finset.mem_univ _,fun he => hwL (by rwa [← he]),
      same_neighbors_nonadj hG hw HLeaf.1.symm⟩
    exact mem_isolatedOn.mpr ⟨Finset.mem_sdiff.mpr ⟨hJ,fun h => Finset.disjoint_left.mp hLB hy h⟩,
      fun x hx ha => (mem_outsideClosed.mp (Finset.mem_sdiff.mp hx).1).2.2 (by rw [HLeaf.2 x ha]; exact hw.symm)⟩
  have E := c1_two_isolates_domain_factor hG.isAcyclic hr hL K hH
  rw [← vertexMomentL_eq_domainMoment G Finset.univ w (by omega) X] at hV
  have Z : H \ L=J \ (L∪B) := by ext x; simp [H,and_assoc,and_left_comm,and_comm]
  rw [Z] at E
  exact (mul_le_mul_of_nonneg_left hV (c1LeafFactor_nonneg hr _)).trans E

theorem c1_leaves_hit_lower {G : SimpleGraph V} (hG : G.IsTree)
    {v : V} {r : ℕ} (hr : 3≤r) (hm : IsAdmissible G Finset.univ (2*(r : ℤ)))
    (L : Finset V) (hL : L.card≤3) (Dmin : ℚ)
    (hData : ∀ y∈L, LeafAt G y v ∧ Dmin≤vertexMomentL G Finset.univ y r X) :
    c1LeafFactorSum r L.card*Dmin≤neighborHitValue G v r L := by
  induction L using Finset.induction_on with
  | empty => simp [neighborHitValue,c1LeafFactorSum,Finset.sdiff_empty]
  | @insert y L hy ih =>
    have hL₂ : L.card≤2 := by rw [Finset.card_insert_of_notMem hy] at hL; omega
    obtain ⟨hLeaf,hD⟩ := hData y (Finset.mem_insert_self _ _)
    have hL' (w : V) (hw : w∈L) := hData w (Finset.mem_insert_of_mem hw)
    have J := c1_branch_after_leaves_and_supports hG hLeaf.1.symm hr hm hL₂
      (fun w hw => (hL' w hw).1) (B:=∅) (by simp) (Finset.disjoint_empty_right _) hy
    simp only [Finset.card_empty,pow_zero,one_mul,Finset.union_empty] at J
    have V := mul_le_mul_of_nonneg_left hD (c1LeafFactor_nonneg hr L.card)
    have U := ih (by omega) hL'
    rw [neighbor_hit_increment (by omega) hLeaf.1.symm hy,Finset.card_insert_of_notMem hy,c1LeafFactorSum,
      Finset.sum_range_succ,add_mul]
    exact add_le_add U (V.trans J)

theorem c1_supports_after_leaves_hit_lower {G : SimpleGraph V} (hG : G.IsTree)
    {v : V} {r : ℕ} (hr : 3≤r) (hm : IsAdmissible G Finset.univ (2*(r : ℤ)))
    {L : Finset V} (hL : L.card≤2) (hLeaf : ∀ y∈L,LeafAt G y v)
    (B : Finset V) (hLB : Disjoint L B) (Δ : ℚ)
    (hB : ∀ w∈B, G.Adj v w ∧ (∃ y : V, LeafAt G y w ∧ y≠v) ∧
        Δ≤vertexMomentL G Finset.univ w r X) :
    neighborHitValue G v r L+
      c1LeafFactor r L.card*(3*(1-(2/3 : ℚ)^B.card)*Δ)≤neighborHitValue G v r (L∪B) := by
  induction B using Finset.induction_on with
  | empty => simp
  | @insert w B hw ih =>
    obtain ⟨hvw,hP,hDw⟩ := hB w (Finset.mem_insert_self _ _)
    have hb (z : V) (hz : z∈B) := hB z (Finset.mem_insert_of_mem hz)
    have hwL : w∉L := fun h => Finset.disjoint_left.mp hLB h (Finset.mem_insert_self _ _)
    have hLB' : Disjoint L B := hLB.mono_right (Finset.subset_insert _ _)
    have dw : w∉L∪B := by simp [hw,hwL]
    have J := c1_branch_after_leaves_and_supports hG hvw hr hm hL hLeaf
      (B:=B) (fun u hu => ⟨(hb u hu).1,fun e => hw (by rwa [← e]),(hb u hu).2.1⟩) hLB' hwL
    have V := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hDw (by positivity : (0:ℚ)≤(2/3)^B.card))
      (c1LeafFactor_nonneg hr L.card)
    have U := ih hLB' hb
    rw [show L∪insert w B=insert w (L∪B) by ext z; simp [or_left_comm],
      neighbor_hit_increment (by omega) hvw dw,Finset.card_insert_of_notMem hw,pow_succ]
    linarith only [J,V,U]

theorem c1_support_leaf_hit_budget {G : SimpleGraph V} (hG : G.IsTree)
    {v y : V} (hy : LeafAt G y v) {r : ℕ} (hr : 3≤r)
    (hm : IsAdmissible G Finset.univ (2*(r : ℤ)))
    (L B : Finset V) (hyL : y∉L) (hyB : y∉B) (hLB : Disjoint L B)
    (hL : L.card≤2) (Dmin Δ : ℚ)
    (hLeaf : ∀ w∈L, LeafAt G w v ∧ Dmin≤vertexMomentL G Finset.univ w r X)
    (hB : ∀ w∈B, G.Adj v w ∧ (∃ z : V, LeafAt G z w ∧ z≠v) ∧
      Δ≤vertexMomentL G Finset.univ w r X) :
    c1LeafFactorSum r L.card*Dmin+c1LeafFactor r L.card*(3*(1-(2/3 : ℚ)^B.card)*Δ) ≤
      c1P G r-vertexMomentL G Finset.univ v r 1-vertexMomentL G Finset.univ v r X := by
  have E := c1_leaves_hit_lower hG hr hm L (by omega) Dmin hLeaf
  have F := c1_supports_after_leaves_hit_lower hG hr hm hL (fun w hw => (hLeaf w hw).1) B hLB Δ hB
  have HA (u : V) (hu : u∈L∪B) : G.Adj v u := by
    rcases Finset.mem_union.mp hu with H|H
    · exact (hLeaf u H).1.1.symm
    · exact (hB u H).1
  have HN : y∉L∪B := fun h => (Finset.mem_union.mp h).elim hyL hyB
  have K := c1_support_hit_without_leaf (r:=r) hy HA HN (by omega)
  exact ((add_le_add E le_rfl).trans F).trans K

#print axioms c1_leaves_hit_lower
#print axioms c1_supports_after_leaves_hit_lower
#print axioms c1_support_leaf_hit_budget

#print axioms c1_two_isolates_domain_factor
#print axioms c1_support_hit_without_leaf

end HTTrees.Exterior
