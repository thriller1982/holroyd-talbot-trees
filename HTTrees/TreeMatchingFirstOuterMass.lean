module

public import HTTrees.TreeMatchingOuterMass
public import HTTrees.TreeMatchingFirstExceptionCount
public import HTTrees.TreeTerminalManyBound

@[expose] public section

namespace HTTrees.Exterior

open ExactCover PowerSeries ForestAnalytic

variable {V : Type} [LinearOrder V] [Fintype V] {G : SimpleGraph V}

theorem matching_first_outer_mass {n r k : ℕ} {G : SimpleGraph (Fin n)} (hG : G.IsTree)
    (hr : 62≤r) (hm : IsAdmissible G Finset.univ (2*(r:ℤ)))
    (hn : 4*r≤n) (hn' : (n:ℚ)≤4441/1000*(r:ℚ))
    {δ : ℚ} (hδ : 0≤δ) (hδ' : δ≤22545/100000) (hQ : c1Q G r≤1-δ)
    (ht : (362/1000:ℚ)≤c1T G r) (hδs : δ≤matchingDeltaStar (c1T G r))
    (hk : (c1T G r≤368/1000 ∧ k=6) ∨ (368/1000≤c1T G r ∧ k=5))
    (hTwo : ∀ w,(leavesAt G Finset.univ w).card≤2)
    (hNo : ∀ w∈supportVertices G,(leavesAt G Finset.univ w).card=2 → (c1SupportNeighbors G w).card=0)
    (hDeg : ∀ w∈supportVertices G,(c1SupportNeighbors G w).card≤3) :
    let t := c1T G r
    let B := matchingB t δ
    let α := matchingRawAlpha (r:ℚ) ((n:ℚ)-4*r) δ
    ((Finset.univ \ matchingCore G).card:ℚ)*(B/2)+
      ((matchingTerminalSupports G).card:ℚ)*α+
      ((matchingTerminalSupports G \ matchingRareTerminal G k).card:ℚ)*(3/1000)+
      (3/2)*(c1DoubleSupports G).card*(α+3/1000) ≤
      ∑ v∈Finset.univ \ matchingCore G,matchingAdjusted G r v := by
  classical
  let t := c1T G r
  let B := matchingB t δ
  let ξ := (n:ℚ)-4*r
  let α := matchingRawAlpha (r:ℚ) ξ δ
  let T := matchingTerminalSupports G
  let S := supportVertices G
  let L (s : Fin n) := leavesAt G Finset.univ s
  let F (s : Fin n) := insert s (L s)
  let R := matchingRareTerminal G k
  let Y (s : Fin n) : ℚ := if s∈R then 0 else 3/1000
  change ((Finset.univ \ matchingCore G).card:ℚ)*(B/2)+(T.card:ℚ)*α+
    ((T \ R).card:ℚ)*(3/1000)+(3/2)*(c1DoubleSupports G).card*(α+3/1000)≤_
  have P := c1P_pos hG.isAcyclic (by omega : 0<r) hm
  have rq : (62:ℚ)≤r := by exact_mod_cast hr
  have ξ0 : 0≤ξ := by
    have H : (4:ℚ)*r≤n := by exact_mod_cast hn
    dsimp [ξ]
    linarith only [H]
  have ξ' : ξ≤441/1000*r := by dsimp [ξ]; linarith
  have αU : α≤66/10000 := by
    unfold α matchingRawAlpha
    have R : ((5/100)*ξ+43/100)/(r:ℚ)≤(5/100)*(441/1000)+(43/100)/62 := by
      apply (div_le_iff₀ (by linarith : 0<(r:ℚ))).mpr
      linarith only [ξ',rq]
    have K := mul_le_mul R hδ' hδ (by norm_num)
    exact K.trans (by norm_num)
  have extra : (3/2)*(α+3/1000)≤matchingH0 t δ/2 := by
    have tl : (362/1000:ℚ)≤t := ht
    unfold matchingH0
    norm_num [templateR] at ⊢
    linarith only [αU,tl,hδ']
  have localMass (s : Fin n) (hs : s∈S) :
      ((F s).card:ℚ)*(B/2)+(if s∈T then α+Y s else 0)+
        (if (L s).card=2 then (3/2)*(α+3/1000) else 0)≤∑ w∈F s,c1D G r w := by
    have E := matching_leaf_block_mass P s
    change (∑ w∈F s,c1D G r w)=c1D G r s+((L s).card:ℚ)*(t-c1E G r s) at E
    rw [E,show (F s).card=(L s).card+1 from Finset.card_insert_of_notMem
      (fun h => (mem_leavesAt.mp h).2.1.ne rfl)]
    have i3 := matching_low_isolates_on_support_or_leaf hG (b:=3) (by simpa using (show 3≤n by omega)) (fun w _=>hTwo w)
      hNo (by decide) (fun w hw _=>hDeg w hw) s (Or.inl hs)
    have i9 : matchingLinkIsolates G s≤9 := i3.trans (by decide)
    have rat := matching_weights_ratio_bound hG.isAcyclic hr hm i9 (j:=2) (i:=9) (x:=templateR)
      (Or.inr ⟨rfl,Or.inl ⟨rfl,rfl⟩⟩)
    change c1E G r s<templateR*c1D G r s at rat
    obtain ⟨y,hy⟩ := mem_supportVertices.mp hs
    have dl := c1_d_leaf_support P hy
    have q := (c1Sigma_le_Q (by omega) P y).trans hQ
    have d0 : δ≤c1D G r s := by linarith only [dl,q]
    by_cases H : s∈T
    · have hOne := (matching_terminal_mem_data H).2
      change (L s).card=1 at hOne
      rw [hOne,ite_eq_left H,ite_eq_right (by decide : ¬(1:ℕ)=2)]
      obtain ⟨z,c,hz,hc,a,hW⟩ := matching_terminal_weight hG hr hm hn hn' hδ hQ H
      have Ec := matching_terminal_core_unique H hc a
      have F := c1_leaf_d_second P hz
      change B+α+matchingBonus t δ (c1E G r c)≤c1D G r s+c1D G r z at hW
      have Yc : Y s≤matchingBonus t δ (c1E G r c) := by
        unfold Y
        by_cases Rm : s∈R
        · rw [ite_eq_left Rm]
          unfold matchingBonus
          exact mul_nonneg (by norm_num [matchingLambda,templateR]) (le_max_right _ _)
        · rw [ite_eq_right Rm]
          have K : k≤matchingTerminalCount G c := by
            by_contra! h
            exact Rm (Finset.mem_filter.mpr ⟨H,by rwa [Ec]⟩)
          have cap := matching_many_terminal_bound hG hr (hk.elim (fun h=>Or.inr h.2) (fun h=>Or.inl h.2)) hm hc K
          apply matching_first_many_terminal_bonus ht hδs (k:=k)
          rcases hk with ⟨h,rfl⟩|⟨h,rfl⟩
          · exact Or.inl ⟨h,rfl,cap⟩
          · exact Or.inr ⟨h,rfl,cap⟩
      norm_num
      linarith only [F,hW,Yc]
    · rw [ite_eq_right H]
      have k0 := c1_mem_support_iff_card_pos.mp hs
      have k2 := hTwo s
      by_cases K : (L s).card=2
      · rw [K,ite_eq_left rfl]
        norm_num
        unfold B matchingB
        unfold matchingH0 at extra
        nlinarith only [extra,rat,d0,mul_le_mul_of_nonneg_left d0 (show 0≤1-2*templateR by norm_num [templateR])]
      · have K' : (L s).card=1 := by change 0<(L s).card at k0; change (L s).card≤2 at k2; omega
        rw [K',ite_eq_right (by decide : ¬(1:ℕ)=2)]
        norm_num
        unfold B matchingB
        nlinarith only [rat,d0,mul_le_mul_of_nonneg_left d0 (show 0≤1-templateR by norm_num [templateR])]
  have SUM := Finset.sum_le_sum localMass
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.sum_mul,← Nat.cast_sum,
    ← Finset.card_biUnion (c1_support_blocks_disjoint hG (by rw [Fintype.card_fin]; omega)),
    matching_outer_blocks,
    ← Finset.sum_filter,← Finset.sum_filter] at SUM
  have Rsum : (∑ s∈S.filter (fun v => v∈T),(α+Y s))=(T.card:ℚ)*α+(∑ s∈T,Y s) := by
    have E : S.filter (fun v => v∈T)=T := by
      apply Finset.Subset.antisymm
      · exact fun v hv => (Finset.mem_filter.mp hv).2
      · exact fun v hv => Finset.mem_filter.mpr ⟨(matching_terminal_mem_data hv).1,hv⟩
    rw [E,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul]
  have Ysum : (∑ s∈T,Y s)=((T \ R).card:ℚ)*(3/1000) := by
    have H : (∑ s∈T,Y s)=∑ s∈T,(if s∉R then (3/1000:ℚ) else 0) := by
      apply Finset.sum_congr rfl
      intro s _
      by_cases h : s∈R <;> simp [Y,h]
    have E : T.filter (fun s => s∉R)=T \ R := by ext s; simp
    rw [H,← Finset.sum_filter,E,Finset.sum_const,nsmul_eq_mul]
  rw [Rsum,Ysum,show S.filter (fun v => (L v).card=2)=c1DoubleSupports G from rfl,
    Finset.sum_const,nsmul_eq_mul,← Finset.sum_biUnion (c1_support_blocks_disjoint hG (by rw [Fintype.card_fin]; omega)),
    matching_outer_blocks] at SUM
  refine (show _≤∑ v∈Finset.univ \ matchingCore G,c1D G r v by nlinarith only [SUM]).trans ?_
  exact Finset.sum_le_sum fun v _ => le_max_left _ _

#print axioms matching_first_outer_mass

end HTTrees.Exterior
