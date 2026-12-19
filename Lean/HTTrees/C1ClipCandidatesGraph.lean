module

public import HTTrees.C1ClipReplaySound
public import HTTrees.C1ClipClassGraph

@[expose] public section

namespace HTTrees.Exterior

open ExactCover PowerSeries ForestAnalytic
open scoped PowerSeries

variable {V : Type} [LinearOrder V] [Fintype V]

theorem c1_foldl_max_init (a : ℚ) (L : List ℕ) (f : ℕ → ℚ) :
    a≤ L.foldl (fun x i => max x (f i)) a := by
  induction L generalizing a with
  | nil => exact le_rfl
  | cons i L ih => exact (le_max_left a (f i)).trans (ih _)

theorem c1_foldl_max_mem (a : ℚ) (L : List ℕ) (f : ℕ → ℚ) {i : ℕ} (hi : i∈L) :
    f i≤ L.foldl (fun x j => max x (f j)) a := by
  induction L generalizing a with
  | nil => simp at hi
  | cons j L ih =>
    rcases List.mem_cons.mp hi with rfl|hi
    · exact (le_max_right a (f i)).trans (c1_foldl_max_init _ _ _)
    · exact ih _ hi

theorem c1_foldl_max_upper (a c : ℚ) (L : List ℕ) (f : ℕ → ℚ)
    (ha : a≤c) (h : ∀ i∈L,f i≤c) : L.foldl (fun x j => max x (f j)) a≤c := by
  induction L generalizing a with
  | nil => exact ha
  | cons j L ih =>
    exact ih _ (max_le ha (h j List.mem_cons_self)) (fun k hk => h k (List.mem_cons_of_mem _ hk))

theorem c1_support_plus_subset {G : SimpleGraph V} (hG : G.IsTree)
    {r : ℕ} (hr : 3≤r) (hm : IsAdmissible G Finset.univ (2*(r : ℤ)))
    {v x : V} (hv : ∀ w, ¬ LeafAt G v w) (hx : G.Adj v x)
    {b : ℕ} (hb : b≤((c1SupportNeighbors G v).erase x).card)
    {δ : ℚ} (hd : ∀ u∈supportVertices G,δ≤c1D G r u) :
    c1Sigma G r v≤1-c1Hit b*δ-c1Survive b*c1D G r x := by
  classical
  have P := c1P_pos hG.isAcyclic (by omega) hm
  obtain ⟨S,hS,hCard⟩ := Finset.exists_subset_card_eq hb
  have hxS : x∉S := fun h => (Finset.mem_erase.mp (hS h)).1 rfl
  have D (w : V) (hw : w∈S) :
      G.Adj v w ∧ (∃ y : V, LeafAt G y w ∧ y≠v) ∧ δ≤ c1D G r w := by
    obtain ⟨ha,hp⟩ := Finset.mem_inter.mp (Finset.mem_erase.mp (hS hw)).2
    obtain ⟨y,hy⟩ := mem_supportVertices.mp hp
    exact ⟨mem_fractionalNeighbors.mp ha,⟨y,hy,fun h => hv w (h ▸ hy)⟩,hd w hp⟩
  have H := c1_normalized_support_plus_hit hG hr hm P S hx hxS D
  rw [hCard] at H
  unfold c1Hit c1Survive
  linarith only [H]

theorem c1_clip_core_not_leaf {G : SimpleGraph V} {v : V}
    (hv : c1GraphClipClass G v<15) {w : V} : ¬ LeafAt G v w := by
  intro hl
  have E := c1GraphClipClass_eq_support.mpr (Or.inr ⟨w,hl⟩)
  omega

theorem c1_clip_core_not_support {G : SimpleGraph V} {v : V}
    (hv : c1GraphClipClass G v<15) : v∉supportVertices G := by
  intro hs
  have E := c1GraphClipClass_eq_support.mpr (Or.inl hs)
  omega

theorem c1_clip_core_class_eq {G : SimpleGraph V} {v : V}
    (hv : c1GraphClipClass G v<15) :
    c1GraphClipClass G v=min 14 (c1SupportNeighbors G v).card := by
  have H : ¬ (v∈supportVertices G ∨ ∃ w,LeafAt G v w) :=
    fun h => (Nat.ne_of_lt hv) (c1GraphClipClass_eq_support.mpr h)
  unfold c1GraphClipClass
  exact if_neg H

theorem c1_clip_graph_keep_candidate {G : SimpleGraph V} (hG : G.IsTree)
    {r : ℕ} (hr : 3≤r) (hm : IsAdmissible G Finset.univ (2*(r : ℤ)))
    {j v : V} (hv : c1GraphClipClass G v<15) (hjv : G.Adj j v)
    {cs : Array C1ReplayCase} {d mlo L A : ℚ}
    (hd : ∀ u∈supportVertices G,d≤c1D G r u)
    (hH : 0≤cs[c1GraphClipClass G v]!.H) (hτ : 0≤cs[c1GraphClipClass G v]!.tau)
    (hτj : 0<cs[c1GraphClipClass G j]!.tau)
    (hAj : mlo≤cs[c1GraphClipClass G j]!.tau*c1D G r j)
    (hD : c1D G r v≤cs[c1GraphClipClass G v]!.H*c1Sigma G r v)
    (hA : A≤cs[c1GraphClipClass G v]!.tau*c1D G r v) (hL : L≤A) :
    c1GraphClipClass G v∈c1ClipCandidates cs (c1GraphClipClass G j) d mlo L := by
  classical
  unfold c1ClipCandidates
  apply List.mem_filter.mpr
  use List.mem_range.mpr hv
  by_cases hj : c1GraphClipClass G j=15
  · simp [hj]
  · have hj' : c1GraphClipClass G j<15 := lt_of_le_of_ne (c1GraphClipClass_le G j) hj
    have hz : j∉c1SupportNeighbors G v := fun h =>
      c1_clip_core_not_support hj' (Finset.mem_inter.mp h).2
    have hB : c1GraphClipClass G v≤((c1SupportNeighbors G v).erase j).card := by
      rw [Finset.erase_eq_of_notMem hz,c1_clip_core_class_eq hv]
      exact min_le_right _ _
    have S := c1_support_plus_subset hG hr hm (fun _ => c1_clip_core_not_leaf hv) hjv.symm hB hd
    have K := c1_neighbor_class_upper_C17 hH hτ hτj (by unfold c1Survive; positivity) hA hD S hAj
    rw [show (c1GraphClipClass G j == 15)=false from beq_eq_false_iff_ne.mpr hj, Bool.false_or]
    exact decide_eq_true (hL.trans K)

#print axioms c1_clip_graph_keep_candidate

end HTTrees.Exterior
