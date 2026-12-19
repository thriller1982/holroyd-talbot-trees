module

public import HTTrees.TreeSupportMatchingCoreCount

@[expose] public section

namespace HTTrees.Exterior

open ExactCover

variable {V : Type} [LinearOrder V] [Fintype V]

/-- Feasibility of the M3 component marginals. The labels only need
to distinguish singleton, two-vertex and larger induced components. -/
theorem matching_component_marginal_assignment {G : SimpleGraph V} (hG : G.IsTree)
    (root : V) {r : ℕ} (hm : MinRankOn G Finset.univ (2*r)) (A : Finset V) (size : V → ℕ)
    (hA : ∀ v∈A, ∃ w∈A, G.Adj v w)
    (hC : ∀ v∉A, ∃ u w, u≠w ∧ G.Adj v u ∧ G.Adj v w)
    (hCC : ∀ {v w}, v∉A → w∉A → G.Adj v w → size v=size w ∧ size v≠1)
    (hTwo : ∀ {v u w}, v∉A → u∉A → w∉A → size v=2 →
      G.Adj v u → G.Adj v w → u=w) :
    (2*r:ℚ)≤∑ v : V, if v∈A then 1/2 else if size v=1 then 0 else if size v=2 then 1/4 else 1/3 := by
  classical
  let p (v : V) : ℚ := if v∈A then 1/2 else if size v=1 then 0 else if size v=2 then 1/4 else 1/3
  have pLow (v : V) : 0≤p v := by
    unfold p
    split <;> (try split) <;> (try split) <;> norm_num
  have pHigh (v : V) : p v≤(1/2:ℚ) := by
    unfold p
    split <;> (try split) <;> (try split) <;> norm_num
  have B := tree_fractional_domination_bound hG root hm p pLow
    (fun v => (pHigh v).trans (by norm_num)) (fun v w _ => by linarith only [pHigh v,pHigh w])
    (by
      intro v
      by_cases hv : v∈A
      · obtain ⟨w,hw,hvw⟩ := hA v hv
        have S : p w≤∑ z∈fractionalNeighbors G v,p z :=
          Finset.single_le_sum (fun z _ => pLow z) (mem_fractionalNeighbors.mpr hvw)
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
        have S := Finset.sum_le_sum_of_subset_of_nonneg (f:=p) D (fun z _ _ => pLow z)
        rw [Finset.sum_insert (by simpa using ne), Finset.sum_singleton] at S
        suffices E : 1≤p v+p u+p w by linarith only [S,E]
        by_cases L : size v=1
        · have uA : u∈A := by by_contra x; exact (hCC hv x hu).2 L
          have wA : w∈A := by by_contra x; exact (hCC hv x hw).2 L
          norm_num [p,hv,L,uA,wA]
        · by_cases T : size v=2
          · by_cases uA : u∈A
            · by_cases wA : w∈A
              · norm_num [p,hv,L,T,uA,wA]
              · have W : size w=2 := (hCC hv wA hw).1.symm.trans T
                norm_num [p,hv,L,T,uA,wA,W,show size w≠1 by omega]
            · have wA : w∈A := by by_contra x; exact ne (hTwo hv uA x T hu hw)
              have U : size u=2 := (hCC hv uA hu).1.symm.trans T
              norm_num [p,hv,L,T,uA,wA,U,show size u≠1 by omega]
          · have P (z : V) (hz : G.Adj v z) : (1/3:ℚ)≤p z := by
              by_cases zA : z∈A
              · norm_num [p,zA]
              · have W := (hCC hv zA hz).1
                simpa [p,zA,← W,L,T]
            have pv : p v=1/3 := by simp [p,hv,L,T]
            linarith only [pv,P u hu,P w hw])
  simpa only [Nat.cast_mul,Nat.cast_ofNat,p] using B

/-- The order of the induced-core component containing a vertex. -/
noncomputable def matchingComponentSize (G : SimpleGraph V) (A : Finset V) (v : V) : ℕ := by
  classical
  let B : Set V := {v | v∉A}
  let J := G.induce B
  exact if h : v∉A then
    (Finset.univ.filter fun w : B => J.connectedComponentMk w=J.connectedComponentMk ⟨v,h⟩).card
    else 0

theorem matching_component_marginals_actual {G : SimpleGraph V} (hG : G.IsTree)
    (root : V) {r : ℕ} (hm : MinRankOn G Finset.univ (2*r)) (A : Finset V)
    (hA : ∀ v∈A, ∃ w∈A, G.Adj v w)
    (hC : ∀ v∉A, ∃ u w, u≠w ∧ G.Adj v u ∧ G.Adj v w) :
    (2*r:ℚ)≤∑ v : V, if v∈A then 1/2 else if matchingComponentSize G A v=1 then 0
      else if matchingComponentSize G A v=2 then 1/4 else 1/3 := by
  classical
  let B : Set V := {v | v∉A}
  let J := G.induce B
  let D (v : B) : Finset B := Finset.univ.filter fun w => J.connectedComponentMk w=J.connectedComponentMk v
  have E {v : V} (hv : v∉A) : matchingComponentSize G A v=(D ⟨v,hv⟩).card := by
    unfold matchingComponentSize
    rw [dif_pos hv]
  have self (v : B) : v∈D v := by simp [D]
  have share {v w : V} (hv : v∉A) (hw : w∉A) (a : G.Adj v w) :
      J.connectedComponentMk ⟨v,hv⟩=J.connectedComponentMk ⟨w,hw⟩ :=
    SimpleGraph.ConnectedComponent.sound (show J.Adj ⟨v,hv⟩ ⟨w,hw⟩ from a).reachable
  have own {v w : V} (hv : v∉A) (hw : w∉A) (a : G.Adj v w) :
      (⟨w,hw⟩ : B)∈D ⟨v,hv⟩ := Finset.mem_filter.mpr ⟨Finset.mem_univ _,(share hv hw a).symm⟩
  apply matching_component_marginal_assignment hG root hm A (matchingComponentSize G A) hA hC
  · intro v w hv hw a
    rw [E hv,E hw]
    refine ⟨?_,?_⟩
    · congr 1
      unfold D
      rw [share hv hw a]
    · have hneq : (⟨v,hv⟩ : B)≠⟨w,hw⟩ := fun q => a.ne (congrArg Subtype.val q)
      have H := Finset.one_lt_card.mpr ⟨_,self ⟨v,hv⟩,_,own hv hw a,hneq⟩
      omega
  · intro v u w hv hu hw hs a b
    by_contra C
    have H : ({⟨v,hv⟩,⟨u,hu⟩,⟨w,hw⟩} : Finset B)⊆D ⟨v,hv⟩ := by
      intro q hq
      simp only [Finset.mem_insert,Finset.mem_singleton] at hq
      rcases hq with rfl|rfl|rfl
      · exact self _
      · exact own hv hu a
      · exact own hv hw b
    have h₁ : (⟨v,hv⟩ : B)≠⟨u,hu⟩ := fun q => a.ne (congrArg Subtype.val q)
    have h₂ : (⟨v,hv⟩ : B)≠⟨w,hw⟩ := fun q => b.ne (congrArg Subtype.val q)
    have h₃ : (⟨u,hu⟩ : B)≠⟨w,hw⟩ := fun q => C (congrArg Subtype.val q)
    have K := Finset.card_le_card H
    rw [Finset.card_insert_of_notMem (by simp [h₁,h₂]),Finset.card_insert_of_notMem (by simpa using h₃),
      Finset.card_singleton] at K
    rw [E hv] at hs
    omega

#print axioms matching_component_marginal_assignment
#print axioms matching_component_marginals_actual

end HTTrees.Exterior
