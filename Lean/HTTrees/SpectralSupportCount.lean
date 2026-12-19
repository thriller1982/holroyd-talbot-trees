module

public import HTTrees.TreeSupportMatchingCoreCount
public import HTTrees.TreeTerminalSupportBound

@[expose] public section

namespace HTTrees.Exterior

open ExactCover PowerSeries ForestAnalytic
open scoped BigOperators

variable {V : Type} [LinearOrder V] [Fintype V]

/-- G8 support lower bound. The existing tree fractional-domination
theorem avoids explicitly coloring each residual core component. -/
theorem spectral_support_count {G : SimpleGraph V} (hG : G.IsTree) (hn : 3 ≤ Fintype.card V)
    (root : V) {r : ℕ} (hm : MinRankOn G Finset.univ (2*r))
    (hTwo : ∀ v,(leavesAt G Finset.univ v).card ≤ 2)
    (hNo : ∀ v∈supportVertices G,(leavesAt G Finset.univ v).card=2 →
      ∀ w∈supportVertices G, ¬G.Adj v w) :
    (2*r:ℚ) ≤ (supportVertices G).card+
      ((Finset.univ \ (supportVertices G ∪ c1TreeLeaves G)).card:ℚ)/2 := by
  classical
  let S := supportVertices G
  let L := c1TreeLeaves G
  let K := Finset.univ \ (S∪L)
  let M := S.filter (fun v=>(leavesAt G Finset.univ v).card=2)
  let N := K.filter (fun v=>∃ w∈M,G.Adj v w)
  let Q := K.filter (fun v=>∀ w∈fractionalNeighbors G v,w∈N)
  let Z := L.filter (fun v=>∃ w∈M,G.Adj v w)
  let p (v : V) : ℚ := if v∈M ∨ v∈Q then 1 else if v∈N ∨ v∈Z then 0 else 1/2
  have SL : Disjoint S L := matching_support_leaf_disjoint hG hn
  have left {v : V} (h : v∈K) : v∉S ∧ v∉L := by simpa [K] using h
  have core {v : V} (h₁ : v∉S) (h₂ : v∉L) : v∈K := by simp [K,h₁,h₂]
  have support {v : V} (h : v∈M) : v∈S := (Finset.mem_filter.mp h).1
  have qm {v : V} (h : v∈Q) : v∈K := (Finset.mem_filter.mp h).1
  have nm {v : V} (h : v∈N) : v∈K := (Finset.mem_filter.mp h).1
  have zm {v : V} (h : v∈Z) : v∈L := (Finset.mem_filter.mp h).1
  have nq {v : V} (h : v∈N) : v∉Q := by
    intro hq
    obtain ⟨w,hw,ha⟩ := (Finset.mem_filter.mp h).2
    exact (left (nm ((Finset.mem_filter.mp hq).2 w (mem_fractionalNeighbors.mpr ha)))).1 (support hw)
  have noS {v w : V} (hv : v∈M) (hw : w∈S) : ¬G.Adj v w :=
    hNo v (support hv) (Finset.mem_filter.mp hv).2 w hw
  have zero {v : V} (hv : v∈N ∨ v∈Z) : p v=0 := by
    have H : ¬ (v∈M ∨ v∈Q) := by
      intro h
      rcases hv with hn | hz
      · exact h.elim (fun hM=>(left (nm hn)).1 (support hM)) (nq hn)
      · exact h.elim (fun hM=>Finset.disjoint_left.mp SL (support hM) (zm hz))
          (fun hQ=>(left (qm hQ)).2 (zm hz))
    simp [p,H,hv]
  have one {v : V} (h : v∈M∨v∈Q) : p v=1 := ite_eq_left h
  have half {v : V} (hh : ¬(v∈M∨v∈Q)) (hz : ¬(v∈N∨v∈Z)) : p v=1/2 := by simp [p,hh,hz]
  have p0 (v : V) : 0 ≤ p v := by unfold p; split <;> (try split) <;> norm_num
  have p1 (v : V) : p v ≤ 1 := by unfold p; split <;> (try split) <;> norm_num
  have pHalf (v : V) (hv : ¬(v∈N∨v∈Z)) : 1/2 ≤ p v := by unfold p; simp [hv]; split <;> norm_num
  have one_adj_zero {v w : V} (hv : v∈M∨v∈Q) (ha : G.Adj v w) : p w=0 := by
    rcases hv with hv|hv
    · by_cases hw : w∈L
      · exact zero (Or.inr (Finset.mem_filter.mpr ⟨hw,v,hv,ha.symm⟩))
      · have Ko := core (fun hwS=>noS hv hwS ha) hw
        exact zero (Or.inl (Finset.mem_filter.mpr ⟨Ko,v,hv,ha.symm⟩))
    · exact zero (Or.inl ((Finset.mem_filter.mp hv).2 w (mem_fractionalNeighbors.mpr ha)))
  have ed (v w : V) (ha : G.Adj v w) : p v+p w ≤ 1 := by
    by_cases hv : v∈M∨v∈Q
    · rw [one hv,one_adj_zero hv ha,add_zero]
    by_cases hw : w∈M∨w∈Q
    · rw [one hw,one_adj_zero hw ha.symm,zero_add]
    unfold p
    rw [ite_eq_right hv,ite_eq_right hw]
    split <;> split <;> norm_num
  have hDom (v : V) : 1 ≤ p v+∑ w∈fractionalNeighbors G v,p w := by
    by_cases hv : v∈M∨v∈Q
    · rw [one hv]
      exact le_add_of_nonneg_right (Finset.sum_nonneg fun w _=>p0 w)
    by_cases hz : v∈N∨v∈Z
    · obtain ⟨w,hw,ha⟩ : ∃ w∈M,G.Adj v w := hz.elim (fun h=>(Finset.mem_filter.mp h).2)
        (fun h=>(Finset.mem_filter.mp h).2)
      have L₁ := Finset.single_le_sum (fun w _=>p0 w) (mem_fractionalNeighbors.mpr ha)
      rw [one (Or.inl hw)] at L₁
      rw [zero hz,zero_add]
      exact L₁
    rw [half hv hz]
    have hW : ∃ w,G.Adj v w ∧ ¬(w∈N∨w∈Z) := by
      by_cases sv : v∈S
      · obtain ⟨w,hLeaf⟩ := mem_supportVertices.mp sv
        have lw : w∈L := matching_leaves_mem.mpr ⟨v,hLeaf⟩
        exact ⟨w,hLeaf.1.symm,fun h=>h.elim (fun hN=>(left (nm hN)).2 lw) (fun hZ=>by
          obtain ⟨x,hx,hxa⟩ := (Finset.mem_filter.mp hZ).2
          exact hv (Or.inl (hLeaf.2 _ hxa ▸ hx)))⟩
      · by_cases lv : v∈L
        · obtain ⟨w,hw⟩ := matching_leaves_mem.mp lv
          have sW := mem_supportVertices.mpr ⟨v,hw⟩
          exact ⟨w,hw.1,fun h=>h.elim (fun hN=>(left (nm hN)).1 sW)
            (fun hZ=>Finset.disjoint_left.mp SL sW (zm hZ))⟩
        · have kv := core sv lv
          have hnQ : ¬∀ w∈fractionalNeighbors G v,w∈N :=
            fun h=>hv (Or.inr (Finset.mem_filter.mpr ⟨kv,h⟩))
          push Not at hnQ
          obtain ⟨w,hw,hn⟩ := hnQ
          have ha := mem_fractionalNeighbors.mp hw
          exact ⟨w,ha,fun h=>h.elim hn (fun hZ=>by
            obtain ⟨x,hx⟩ := matching_leaves_mem.mp (zm hZ)
            exact sv (mem_supportVertices.mpr ⟨w,(hx.2 v ha.symm).symm ▸ hx⟩))⟩
    obtain ⟨w,hw,hnw⟩ := hW
    have H₁ := Finset.single_le_sum (fun w _=>p0 w) (mem_fractionalNeighbors.mpr hw)
    linarith only [H₁,pHalf w hnw]
  have qN : Q.card ≤ N.card := by
    let : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    have E (v : V) (hv : v∈Q) : 1 ≤ ((fractionalNeighbors G v∩N).card-1) := by
      obtain ⟨u,hu⟩ := hG.connected.preconnected.exists_adj_of_nontrivial v
      have ex : ∃ w,G.Adj v w∧w≠u := by
        by_contra! h
        have hL : v∈L := matching_leaves_mem.mpr ⟨u,hu,h⟩
        exact (left (qm hv)).2 hL
      obtain ⟨w,hw,ne⟩ := ex
      have hN := (Finset.mem_filter.mp hv).2
      have subs : ({u,w}:Finset V)⊆fractionalNeighbors G v∩N := by
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hh
        · exact Finset.mem_inter.mpr ⟨mem_fractionalNeighbors.mpr hu,hN _ (mem_fractionalNeighbors.mpr hu)⟩
        · obtain rfl := Finset.mem_singleton.mp hh
          exact Finset.mem_inter.mpr ⟨mem_fractionalNeighbors.mpr hw,hN _ (mem_fractionalNeighbors.mpr hw)⟩
      have c := Finset.card_le_card subs
      rw [Finset.card_insert_of_notMem (by simpa using ne.symm),Finset.card_singleton] at c
      omega
    have H := Finset.sum_le_sum E
    simpa using H.trans (tree_neighbor_incidence_excess hG root Q N)
  have core_sum : (∑ v∈K,p v) ≤ (K.card:ℚ)/2 := by
    have NQ : ∀ v∈K,p v=1/2+(if v∈Q then (1/2:ℚ) else 0)-(if v∈N then (1/2:ℚ) else 0) := by
      intro v hv
      have H := left hv
      by_cases hq : v∈Q
      · have nh : v∉N := fun hn=>nq hn hq
        norm_num [one (Or.inr hq),hq,nh]
      by_cases hN : v∈N
      · simp [zero (Or.inl hN),hq,hN]
      · simp [half (fun h=>h.elim (fun hM=>H.1 (support hM)) hq)
          (fun h=>h.elim hN (fun hZ=>H.2 (zm hZ))),hN,hq]
    rw [Finset.sum_congr rfl NQ,Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.sum_filter,←Finset.sum_filter]
    have eQ : K.filter (·∈Q)=Q := by ext v; simp only [Finset.mem_filter]; exact ⟨And.right,fun h=>⟨qm h,h⟩⟩
    have eN : K.filter (·∈N)=N := by ext v; simp only [Finset.mem_filter]; exact ⟨And.right,fun h=>⟨nm h,h⟩⟩
    rw [eQ,eN]
    simp only [Finset.sum_const,nsmul_eq_mul]
    have E : (Q.card:ℚ) ≤ N.card := by exact_mod_cast qN
    linarith
  have leaf_block (v : V) : ∑ w∈leavesAt G Finset.univ v,p w = (if v∈S then 1-p v else 0) := by
    by_cases hv : v∈S
    · rw [ite_eq_left hv]
      by_cases hM : v∈M
      · rw [one (Or.inl hM),sub_self]
        apply Finset.sum_eq_zero
        intro w hw
        have hLeaf := (mem_leavesAt.mp hw).2.1
        exact zero (Or.inr (Finset.mem_filter.mpr ⟨matching_leaves_mem.mpr ⟨v,hLeaf,
          fun x hx=>(mem_leavesAt.mp hw).2.2 x (Finset.mem_univ x) hx⟩,v,hM,hLeaf⟩))
      · have vp : p v=1/2 := half (fun h=>h.elim hM (fun hQ=>(left (qm hQ)).1 hv))
          (fun h=>h.elim (fun hN=>(left (nm hN)).1 hv) (fun hZ=>Finset.disjoint_left.mp SL hv (zm hZ)))
        have vc : (leavesAt G Finset.univ v).card=1 := by
          have pos := c1_mem_support_iff_card_pos.mp hv
          have tb := hTwo v
          have ne : (leavesAt G Finset.univ v).card≠2 := fun e=>hM (Finset.mem_filter.mpr ⟨hv,e⟩)
          omega
        have E (w : V) (hw : w∈leavesAt G Finset.univ v) : p w=1/2 := by
          have hl := mem_leavesAt.mp hw
          have lw : w∈L := matching_leaves_mem.mpr ⟨v,hl.2.1,fun x hx=>hl.2.2 x (Finset.mem_univ x) hx⟩
          exact half (fun h=>h.elim (fun hM=>Finset.disjoint_left.mp SL (support hM) lw)
            (fun hQ=>(left (qm hQ)).2 lw)) (fun h=>h.elim (fun hN=>(left (nm hN)).2 lw) (fun hZ=>by
              obtain ⟨x,hx,hxa⟩ := (Finset.mem_filter.mp hZ).2
              exact hM (hl.2.2 x (Finset.mem_univ x) hxa ▸ hx)))
        rw [vp,Finset.sum_congr rfl E,Finset.sum_const,vc,one_nsmul]; norm_num
    · rw [ite_eq_right hv]
      have E : leavesAt G Finset.univ v=∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_not_pos
        (fun h=>hv (c1_mem_support_iff_card_pos.mpr h)))
      simp [E]
  have blocks : (∑ v∈S,p v)+(∑ v∈L,p v)=S.card := by
    rw [show (∑ v∈L,p v)=∑ v,(if v∈S then 1-p v else 0) by
      change ∑ v∈(Finset.univ.biUnion (leavesAt G Finset.univ)),p v=_
      rw [Finset.sum_biUnion (leavesAt_pairwise_disjoint G Finset.univ)]
      exact Finset.sum_congr rfl (fun v _=>leaf_block v),← Finset.sum_filter,Finset.filter_mem_eq_inter,
      Finset.univ_inter,← Finset.sum_add_distrib]
    simp
  have Tot : ∑ v,p v=(∑ v∈S,p v)+(∑ v∈L,p v)+(∑ v∈K,p v) := by
    rw [← Finset.sum_sdiff (Finset.subset_univ (S∪L)), Finset.sum_union SL]
    unfold K
    ring
  have P := tree_fractional_domination_bound hG root hm p p0 p1 ed hDom
  rw [Tot,blocks] at P
  push_cast at P
  linarith only [P,core_sum]

#print axioms spectral_support_count
end HTTrees.Exterior
