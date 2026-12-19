module

public import HTTrees.TreeMatchingActualClip

@[expose] public section

namespace HTTrees.Exterior

open ExactCover PowerSeries ForestAnalytic

variable {V : Type} [LinearOrder V] [Fintype V] {G : SimpleGraph V}

theorem matching_terminal_exists_core {s : V} (hs : s∈matchingTerminalSupports G) :
    ∃ c∈matchingCore G,G.Adj s c := by
  obtain ⟨_,c,_,H,A,_,_⟩ := matching_terminal_neighbors hs
  exact ⟨c,H,A⟩

noncomputable def matchingTerminalCore (G : SimpleGraph V) (s : V) : V := by
  classical
  exact if h : s∈matchingTerminalSupports G then Classical.choose (matching_terminal_exists_core h) else s

theorem matching_terminal_core_spec {s : V} (hs : s∈matchingTerminalSupports G) :
    matchingTerminalCore G s∈matchingCore G ∧ G.Adj s (matchingTerminalCore G s) := by
  unfold matchingTerminalCore
  rw [dite_eq_left hs]
  exact Classical.choose_spec (matching_terminal_exists_core hs)

theorem matching_terminal_core_unique {s c : V} (hs : s∈matchingTerminalSupports G)
    (hc : c∈matchingCore G) (a : G.Adj s c) : matchingTerminalCore G s=c := by
  obtain ⟨y,z,hy,hz,hA,hne,H⟩ := matching_terminal_neighbors hs
  have E (w : V) (hw : w∈matchingCore G) (ha : G.Adj s w) : w=z :=
    (H w).mp ha |>.resolve_left (fun eq => (matching_core_mem.mp hw).2 (eq.symm ▸ matching_leaves_mem.mpr ⟨s,hy⟩))
  exact (E _ (matching_terminal_core_spec hs).1 (matching_terminal_core_spec hs).2).trans (E c hc a).symm

theorem matching_terminal_fiber {v : V} (hv : v∈matchingCore G) :
    (matchingTerminalSupports G).filter (fun s => matchingTerminalCore G s=v)=
      fractionalNeighbors G v∩matchingTerminalSupports G := by
  classical
  ext s
  constructor
  · intro h
    obtain ⟨hs,a⟩ := Finset.mem_filter.mp h
    have H := (matching_terminal_core_spec hs).2
    rw [a] at H
    exact Finset.mem_inter.mpr ⟨mem_fractionalNeighbors.mpr H.symm,hs⟩
  · intro h
    obtain ⟨a,hs⟩ := Finset.mem_inter.mp h
    exact Finset.mem_filter.mpr ⟨hs,matching_terminal_core_unique hs hv (mem_fractionalNeighbors.mp a).symm⟩

theorem matching_terminal_sum_fiber (F : V → ℚ) :
    (∑ s∈matchingTerminalSupports G,F (matchingTerminalCore G s))=
      ∑ v∈matchingCore G,(matchingTerminalCount G v:ℚ)*F v := by
  classical
  symm
  have E := Finset.sum_fiberwise_of_maps_to (s:=matchingTerminalSupports G) (t:=matchingCore G)
    (g:=matchingTerminalCore G) (fun s hs => (matching_terminal_core_spec hs).1)
    (fun s => F (matchingTerminalCore G s))
  rw [← E]
  apply Finset.sum_congr rfl
  intro v hv
  calc
    _ = ∑ s∈(matchingTerminalSupports G).filter (fun s => matchingTerminalCore G s=v),F v := by
      rw [matching_terminal_fiber hv,Finset.sum_const,nsmul_eq_mul,matchingTerminalCount]
    _ = _ := Finset.sum_congr rfl fun s hs => congrArg F (Finset.mem_filter.mp hs).2.symm

def matchingBonus (t δ e : ℚ) : ℚ := matchingLambda*max (matchingH0 t δ-e) 0

/-- Aggregate M8 after summing each terminal contribution over the
fiber of its unique core neighbor. -/
theorem matching_terminal_reserve_sum {r : ℕ} {δ : ℚ}
    (hδ : δ≤matchingDeltaStar (c1T G r)) (hg : 0≤matchingG (c1T G r))
    (hCore : ∀ v∈matchingCore G, 4≤(c1SupportNeighbors G v).card →
      c1E G r v≤matchingH0 (c1T G r) δ-matchingG (c1T G r)/matchingLambda) :
    ((matchingTerminalSupports G).card:ℚ)*matchingG (c1T G r) ≤
      (∑ s∈matchingTerminalSupports G,matchingBonus (c1T G r) δ (c1E G r (matchingTerminalCore G s)))+
        ∑ v∈matchingCore G, matchingReserved G r δ v := by
  classical
  let t := c1T G r
  let g := matchingG t
  let N := matchingTerminalCount G
  let F (v : V) := matchingBonus t δ (c1E G r v)
  have lp : 0≤matchingLambda := by norm_num [matchingLambda,templateR]
  have hD : 0≤1+2*templateR := by norm_num [templateR]
  have g' : g≤matchingLambda*(matchingH0 t δ-templateR*δ) := by
    refine (min_le_right _ _).trans (mul_le_mul_of_nonneg_left ?_ lp)
    have E := mul_le_mul_of_nonneg_left hδ hD
    unfold matchingH0
    linarith only [E]
  have R (v : V) (hv : v∈matchingCore G) :
      (N v:ℚ)*g≤(N v:ℚ)*F v+matchingReserved G r δ v := by
    have K : (N v:ℚ)≤3 ∨ c1E G r v≤matchingH0 t δ-g/matchingLambda := by
      by_cases J : N v≤3
      · exact Or.inl (by exact_mod_cast J)
      · have L := matching_terminal_count_le (G:=G) v
        exact Or.inr (hCore v hv (by change N v≤_ at L; omega))
    have L := matching_terminal_reserve (show 0≤(N v:ℚ) by positivity) hg g'
      (le_max_right (c1D G r v) (c1E G r v/templateR)) K
    simpa only [F,matchingBonus,mul_assoc,matchingReserved,matchingAdjusted,t,g,N] using L
  have E := Finset.sum_le_sum R
  rw [Finset.sum_add_distrib] at E
  have L := matching_terminal_sum_fiber (G:=G) (fun _=>g)
  simp only [Finset.sum_const,nsmul_eq_mul] at L
  change ((matchingTerminalSupports G).card:ℚ)*g=∑ v∈matchingCore G,(N v:ℚ)*g at L
  rw [← L,← matching_terminal_sum_fiber F] at E
  exact E

#print axioms matching_terminal_sum_fiber
#print axioms matching_terminal_reserve_sum

end HTTrees.Exterior
