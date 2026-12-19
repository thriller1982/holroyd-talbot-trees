module

public import HTTrees.TreeMatchingFirstOrder
public import HTTrees.TreeMatchingTerminalReserve

@[expose] public section

namespace HTTrees.Exterior

open ExactCover

variable {V : Type} [LinearOrder V] [Fintype V] {G : SimpleGraph V}

noncomputable def matchingRareTerminal (G : SimpleGraph V) (k : ℕ) : Finset V :=
  (matchingTerminalSupports G).filter fun s => matchingTerminalCount G (matchingTerminalCore G s)<k

/-- All terminal supports at a core of multiplicity below k satisfy
the same exception bound, even if the core is itself isolated. -/
theorem matching_rare_terminal_count (hG : G.IsTree) [Nontrivial V] (root : V)
    {r k : ℕ} (hm : MinRankOn G Finset.univ (2*r)) (hk : 3≤k) :
    ((matchingRareTerminal G k).card:ℚ)≤2*((k:ℚ)-1)*((Fintype.card V:ℚ)-4*r) := by
  classical
  let A := supportVertices G ∪ c1TreeLeaves G
  let C := matchingCore G
  let S := supportVertices G
  let T := matchingTerminalSupports G
  let R := matchingRareTerminal G k
  let b (v : V) := (c1SupportNeighbors G v).card
  let b' (v : V) := (fractionalNeighbors G v∩A).card
  have P (v : V) (hv : v∈A) : ∃ w∈A,G.Adj v w := by
    rcases Finset.mem_union.mp hv with u|u
    · obtain ⟨w,hw⟩ := mem_supportVertices.mp u
      exact ⟨w,Finset.mem_union_right _ (matching_leaves_mem.mpr ⟨v,hw⟩),hw.1.symm⟩
    · obtain ⟨w,hw⟩ := matching_leaves_mem.mp u
      exact ⟨w,Finset.mem_union_left _ (mem_supportVertices.mpr ⟨v,hw⟩),hw.1⟩
  have J (v : V) (hv : v∉A) : ∃ u w, u≠w ∧ G.Adj v u ∧ G.Adj v w := by
    obtain ⟨u,hu⟩ := hG.connected.preconnected.exists_adj_of_nontrivial v
    have H : ¬ LeafAt G v u := by
      intro L
      exact hv (Finset.mem_union_right _ (matching_leaves_mem.mpr ⟨u,L⟩))
    have R : ¬ ∀ w, G.Adj v w → w=u := fun J => H ⟨hu,J⟩
    push Not at R
    obtain ⟨w,hw,hne⟩ := R
    exact ⟨u,w,hne.symm,hu,hw⟩
  have bEq (v : V) (hv : v∈C) : b' v=b v := by
    change (fractionalNeighbors G v∩A).card=(fractionalNeighbors G v∩S).card
    apply congrArg Finset.card
    ext w
    simp only [A,Finset.mem_inter,Finset.mem_union,c1SupportNeighbors]
    exact ⟨fun ⟨a,h⟩=>⟨a,(matching_noncore_neighbors v w hv (mem_fractionalNeighbors.mp a)).mp
      (fun I=> (Finset.mem_union.mp (show w∈A from Finset.mem_union.mpr h)).elim
        (matching_core_mem.mp I).1 (matching_core_mem.mp I).2)⟩,
      fun ⟨a,h⟩=>⟨a,Or.inl h⟩⟩
  let C1 := C.filter fun v => b v=1
  let C2 := C.filter fun v => 2≤b v
  have H := tree_core_exception_count hG root hm A P J
  change (((C.filter fun v => b' v=1).card:ℚ))+2*(C.filter fun v => 2≤b' v).card≤4*((Fintype.card V:ℚ)-4*r) at H
  have E1 : (C.filter fun v => b' v=1)=C1 := by
    ext v
    simp only [C1,Finset.mem_filter]
    exact and_congr_right (fun hv=>by rw [bEq v hv])
  have E2 : (C.filter fun v => 2≤b' v)=C2 := by
    ext v
    simp only [C2,Finset.mem_filter]
    exact and_congr_right (fun hv=>by rw [bEq v hv])
  rw [E1,E2] at H
  let f (v : V) := ((R.filter fun s => matchingTerminalCore G s=v).card:ℚ)
  have Sf : (∑ v∈C,f v)=(R.card:ℚ) := by
    have E := Finset.sum_fiberwise_of_maps_to (s:=R) (t:=C) (g:=matchingTerminalCore G)
      (fun s hs=>(matching_terminal_core_spec ((Finset.mem_filter.mp hs).1)).1) (fun _=>(1:ℚ))
    simpa only [f,Finset.sum_const,nsmul_eq_mul,mul_one] using E
  have fv (v : V) (hv : v∈C) : f v≤(if v∈C1 then 1 else 0)+(if v∈C2 then (k:ℚ)-1 else 0) := by
    have S₀ : (R.filter fun s => matchingTerminalCore G s=v)⊆(T.filter fun s => matchingTerminalCore G s=v) :=
      fun w hw=>Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hw).1).1,(Finset.mem_filter.mp hw).2⟩
    rw [matching_terminal_fiber hv] at S₀
    have S₁ := Finset.card_le_card S₀
    change (R.filter fun s => matchingTerminalCore G s=v).card≤matchingTerminalCount G v at S₁
    have S₂ := S₁.trans (matching_terminal_count_le (G:=G) v)
    by_cases H : (R.filter fun s => matchingTerminalCore G s=v).Nonempty
    · have f0 : 0<(R.filter fun s => matchingTerminalCore G s=v).card := Finset.card_pos.mpr H
      obtain ⟨s,hs⟩ := H
      obtain ⟨hs,e⟩ := Finset.mem_filter.mp hs
      have K := (Finset.mem_filter.mp hs).2
      rw [e] at K
      by_cases B1 : b v=1
      · have m1 : v∈C1 := Finset.mem_filter.mpr ⟨hv,B1⟩
        have m2 : v∉C2 := by simp [C2,B1]
        rw [ite_eq_left m1,ite_eq_right m2,add_zero]
        change (R.filter fun s => matchingTerminalCore G s=v).card≤b v at S₂
        change ((R.filter fun s => matchingTerminalCore G s=v).card:ℚ)≤1
        exact_mod_cast (show (R.filter fun s => matchingTerminalCore G s=v).card≤1 by omega)
      · have B2 : 2≤b v := by change (R.filter fun s => matchingTerminalCore G s=v).card≤b v at S₂; omega
        have m2 : v∈C2 := Finset.mem_filter.mpr ⟨hv,B2⟩
        have m1 : v∉C1 := by simp [C1,B1]
        rw [ite_eq_left m2,ite_eq_right m1,zero_add]
        have W : (R.filter fun s => matchingTerminalCore G s=v).card≤k-1 := by omega
        simpa [Nat.cast_sub (show 1≤k by omega),f] using (show (((R.filter fun s => matchingTerminalCore G s=v).card:ℕ):ℚ)≤((k-1:ℕ):ℚ) by exact_mod_cast W)
    · have hR := Finset.not_nonempty_iff_eq_empty.mp H
      have K : (1:ℚ)≤k := by exact_mod_cast (show 1≤k by omega)
      simp [f,hR]
      split <;> split <;> linarith
  have Sum := Finset.sum_le_sum (s:=C) fv
  rw [Sf,Finset.sum_add_distrib,← Finset.sum_filter,← Finset.sum_filter] at Sum
  have Q1 : C.filter (fun v => v∈C1)=C1 := by ext v; simp [C1, and_assoc, and_left_comm]
  have Q2 : C.filter (fun v => v∈C2)=C2 := by ext v; simp [C2, and_assoc, and_left_comm]
  rw [Q1,Q2,Finset.sum_const,Finset.sum_const,nsmul_eq_mul,nsmul_eq_mul,mul_one] at Sum
  have K : (3:ℚ)≤k := by exact_mod_cast hk
  have F := mul_le_mul_of_nonneg_left H (show 0≤((k:ℚ)-1)/2 by linarith only [K])
  have I := mul_nonneg (show 0≤((k:ℚ)-1)/2-1 by linarith only [K]) (show (0:ℚ)≤C1.card by positivity)
  change (R.card:ℚ)≤_
  nlinarith only [Sum,F,I]

#print axioms matching_rare_terminal_count

end HTTrees.Exterior
