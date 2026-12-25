module

public import HTTrees.TreeFractionalDomination
public import HTTrees.ForestReduction
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace HTTrees

variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def clipClosed (G : SimpleGraph V) (v : V) : Finset V :=
  insert v (fractionalNeighbors G v)

theorem mem_clipClosed {G : SimpleGraph V} {v u : V} :
    u∈clipClosed G v ↔ u=v ∨ G.Adj v u := by simp [clipClosed]

private theorem clipClosed_symm {G : SimpleGraph V} {v u : V} (h : u∈clipClosed G v) :
    v∈clipClosed G u := by
  rcases mem_clipClosed.mp h with e|e
  · exact mem_clipClosed.mpr (Or.inl e.symm)
  · exact mem_clipClosed.mpr (Or.inr e.symm)

theorem clipDomination_feasible {G : SimpleGraph V} (A : V → ℚ) {m : ℚ}
    (hm : 0<m) (hA : ∀ v, 0≤A v)
    (hClosed : ∀ v, 2*m≤∑ u∈clipClosed G v,A u)
    (hOrder : ∀ v j, (∑ u∈clipClosed G v,min (A u) m)<2*m →
      G.Adj v j → m≤A j → ∀ w, G.Adj j w → w≠v → min (A w) m<min (A v) m) :
    ∃ B : V → ℚ, (∀ v, 0≤B v ∧ B v≤A v ∧ B v≤2*m) ∧
      (∀ j w, G.Adj j w → B j+B w≤2*m) ∧
      ∀ v, 2*m≤∑ u∈clipClosed G v,B u := by
  classical
  let b (u : V) := min (A u) m
  let gap (v : V) := max 0 (2*m-∑ u∈clipClosed G v,b u)
  have b0 (v : V) : 0≤b v := le_min (hA v) hm.le
  have bM (v : V) : b v≤m := min_le_right _ _
  have gap0 (v : V) : 0≤gap v := le_max_left _ _
  have W (v : V) : v∈clipClosed G v := mem_clipClosed.mpr (Or.inl rfl)
  have L (v : V) (h : 0<gap v) : (∑ u∈clipClosed G v,b u)<2*m := by
    dsimp only [gap] at h
    rcases lt_max_iff.mp h with h0|h1
    · exact (lt_irrefl _ h0).elim
    · exact sub_pos.mp h1
  have Split (v j : V) (hj : j∈clipClosed G v) (q : V → ℚ) :
      ∑ u∈clipClosed G v,q u = q j+∑ u∈(clipClosed G v).erase j,q u := by
    rw [add_comm,Finset.sum_erase_add _ _ hj]
  have Cap (v : V) (hv : 0<gap v) : ∃ j∈clipClosed G v,b j=m := by
    by_contra! h
    have E : ∑ u∈clipClosed G v,b u=∑ u∈clipClosed G v,A u := by
      apply Finset.sum_congr rfl
      intro u hu
      exact min_eq_left (le_of_not_ge (fun hh => h u hu (min_eq_right hh)))
    have T := L v hv
    rw [E] at T
    exact (not_lt_of_ge (hClosed v)) T
  have OneCap (v j w : V) (hv : 0<gap v) (hj : j∈clipClosed G v) (hw : w∈clipClosed G v)
      (hmj : b j=m) (hne : w≠j) : b w<m := by
    by_contra! h
    have H := Finset.single_le_sum (f:=b) (s:=(clipClosed G v).erase j)
      (fun x _ => b0 x) (Finset.mem_erase.mpr ⟨hne,hw⟩)
    have E := L v hv
    rw [Split v j hj b,hmj] at E
    linarith
  have Top (j : V) : ∃ v∈clipClosed G j, ∀ w∈clipClosed G j,gap w≤gap v :=
    Finset.exists_max_image (clipClosed G j) gap ⟨j,W j⟩
  choose t ht htop using Top
  let inc (j : V) := if b j=m then gap (t j) else 0
  let B (j : V) := b j+inc j
  have inc0 (j : V) : 0≤ inc j := by by_cases h : b j=m <;> simp [inc,h,gap0]
  have positive (j : V) (hj : 0< inc j) : b j=m ∧ 0<gap (t j) := by
    by_cases h : b j=m
    · exact ⟨h,by simpa [inc,h] using hj⟩
    · simp [inc,h] at hj
  have Bge (j : V) : b j≤B j := le_add_of_nonneg_right (inc0 j)
  have B0 (j : V) : 0≤B j := (b0 j).trans (Bge j)
  have B0' (j : V) (h : ¬0< inc j) : B j=b j := by
    have E := le_antisymm (le_of_not_gt h) (inc0 j)
    simp [B,E]
  have gapEq (v : V) (h : 0<gap v) : gap v=2*m-∑ u∈clipClosed G v,b u :=
    max_eq_right (sub_nonneg.mpr (L v h).le)
  have Bbound (j : V) : B j≤A j ∧ B j≤2*m := by
    by_cases H : 0< inc j
    · obtain ⟨hbm,hg⟩ := positive j H
      have hj := clipClosed_symm (ht j)
      have E : (∑ u∈(clipClosed G (t j)).erase j,b u)=∑ u∈(clipClosed G (t j)).erase j,A u := by
        apply Finset.sum_congr rfl
        intro u hu
        obtain ⟨hne,hmem⟩ := Finset.mem_erase.mp hu
        have J := OneCap (t j) j u hg hj hmem hbm hne
        exact min_eq_left (by by_contra! h; simpa [b,min_eq_right h.le] using J)
      have C := hClosed (t j)
      rw [Split (t j) j hj A] at C
      have Z : 0≤∑ u∈(clipClosed G (t j)).erase j,b u := Finset.sum_nonneg (fun x _ => b0 x)
      dsimp only [B,inc]
      rw [if_pos hbm,gapEq _ hg,Split (t j) j hj b]
      constructor <;> linarith only [C,E,Z]
    · rw [B0' j H]
      exact ⟨min_le_left _ _,(bM j).trans (by linarith)⟩
  have edge_raise (j w : V) (hj : 0< inc j) (hadj : G.Adj j w) :
      B j+b w≤2*m ∧ b w<m := by
    obtain ⟨hbm,hg⟩ := positive j hj
    let v := t j
    have hv := clipClosed_symm (ht j)
    have hn : w≠j := hadj.ne.symm
    have hsum : b j+b w≤∑ u∈clipClosed G v,b u ∧ b w<m := by
      by_cases Wv : w∈clipClosed G v
      · have E := Finset.single_le_sum (f:=b) (s:=(clipClosed G v).erase j)
          (fun x _ => b0 x) (Finset.mem_erase.mpr ⟨hn,Wv⟩)
        rw [Split v j hv b]
        exact ⟨add_le_add le_rfl E,OneCap v j w hg hv Wv hbm hn⟩
      · have hJ : G.Adj v j := by
          rcases mem_clipClosed.mp hv with e|e
          · exact (Wv (mem_clipClosed.mpr (Or.inr (show G.Adj v w by change j=t j at e; dsimp only [v]; rw [← e]; exact hadj)))).elim
          · exact e
        have hne : w≠v := fun e => Wv (mem_clipClosed.mpr (Or.inl e))
        have hV : v≠j := hJ.ne
        have hcap : m≤A j := hbm.symm.le.trans (min_le_left _ _)
        have I := hOrder v j (L v hg) hJ hcap w hadj hne
        have E := Finset.single_le_sum (f:=b) (s:=(clipClosed G v).erase j)
          (fun x _ => b0 x) (Finset.mem_erase.mpr ⟨hV,W v⟩)
        rw [Split v j hv b]
        exact ⟨add_le_add le_rfl (I.le.trans E),I.trans_le (bM v)⟩
    refine ⟨?_,hsum.2⟩
    dsimp only [B,inc]
    rw [if_pos hbm,gapEq _ hg]
    exact (by have H := hsum.1; dsimp only [v] at H; linarith)
  refine ⟨B,fun v => ⟨B0 v,(Bbound v).1,(Bbound v).2⟩,?_,?_⟩
  · intro j w he
    by_cases hj : 0< inc j
    · obtain ⟨L,h⟩ := edge_raise j w hj he
      rw [B0' w (fun z => (not_lt_of_ge (positive w z).1.ge) h)]
      exact L
    · by_cases hw : 0< inc w
      · rw [B0' j hj,add_comm]
        exact (edge_raise w j hw he.symm).1
      · rw [B0' j hj,B0' w hw]
        linarith only [bM j,bM w]
  · intro v
    by_cases hg : 0<gap v
    · obtain ⟨j,hj,hbm⟩ := Cap v hg
      have hinc : gap v≤ inc j := by
        dsimp only [inc]
        rw [if_pos hbm]
        exact htop j v (clipClosed_symm hj)
      have E := Finset.sum_le_sum (s:=(clipClosed G v).erase j) (fun u _ => Bge u)
      rw [Split v j hj B]
      dsimp only [B] at ⊢
      rw [gapEq v hg,Split v j hj b] at hinc
      linarith only [E,hinc]
    · have h := le_of_not_gt hg
      have E := le_max_right 0 (2*m-∑ u∈clipClosed G v,b u)
      have F := Finset.sum_le_sum (s:=clipClosed G v) (fun u _ => Bge u)
      dsimp only [gap] at h
      linarith only [E,h,F]

theorem tree_C1_clipping_bound {G : SimpleGraph V} (hG : G.IsTree) (root : V) {K : ℕ}
    (hRank : MinRankOn G Finset.univ K) (A : V → ℚ) {m : ℚ}
    (hm : 0<m) (hA : ∀ v, 0≤A v)
    (hClosed : ∀ v, 2*m≤∑ u∈clipClosed G v,A u)
    (hOrder : ∀ v j, (∑ u∈clipClosed G v,min (A u) m)<2*m →
      G.Adj v j → m≤A j → ∀ w, G.Adj j w → w≠v → min (A w) m<min (A v) m) :
    (K : ℚ)*(2*m)≤∑ v,A v := by
  obtain ⟨B,hB,hE,hD⟩ := clipDomination_feasible A hm hA hClosed hOrder
  have hp : 0<2*m := by linarith
  let p (v : V) := B v/(2*m)
  have L := tree_fractional_domination_bound hG root hRank p
    (fun v => div_nonneg (hB v).1 hp.le)
    (fun v => (div_le_iff₀ hp).mpr (by simpa using (hB v).2.2))
    (by
      intro v w h
      dsimp only [p]
      rw [← add_div]
      exact (div_le_iff₀ hp).mpr (by simpa using hE v w h))
    (by
      intro v
      have E := hD v
      rw [clipClosed,Finset.sum_insert (fun h => (mem_fractionalNeighbors.mp h).ne rfl)] at E
      dsimp only [p]
      simp only [div_eq_mul_inv,← Finset.sum_mul,← add_mul]
      rw [← div_eq_mul_inv]
      exact (le_div_iff₀ hp).mpr (by simpa using E))
  change (K : ℚ)≤∑ v,B v/(2*m) at L
  simp only [div_eq_mul_inv,← Finset.sum_mul] at L
  rw [← div_eq_mul_inv] at L
  exact ((le_div_iff₀ hp).mp L).trans (Finset.sum_le_sum (fun v _ => (hB v).2.1))

#print axioms tree_C1_clipping_bound
#print axioms clipDomination_feasible

end HTTrees
