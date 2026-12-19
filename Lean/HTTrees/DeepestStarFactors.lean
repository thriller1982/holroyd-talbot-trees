module

public import HTTrees.DeepestStarBranches
public import HTTrees.ForestComponentFamily
public import HTTrees.ForestArmWeights

@[expose] public section

namespace HTTrees.ForestAnalytic

open PowerSeries
open scoped BigOperators PowerSeries

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}

theorem deepest_star_factors (hG : G.IsTree) {r x : V}
    (hmax : ∀ w, G.dist r w ≤ G.dist r x + 2)
    (s : Finset V) (hs : s ⊆ upperNeighbors G r x)
    (hpos : ∀ i ∈ s, (upperNeighbors G r i).Nonempty) :
    let B := s.biUnion (upperNeighbors G r)
    let A := s ∪ B
    let k := fun i => ArmKind.star ((upperNeighbors G r i).card-1)
    forestH G A s.card = (∏ i ∈ s,(k i).P) ∧
      forestH G B s.card = (∏ i ∈ s,(k i).R) ∧
      (∑ i ∈ s,((k i).rIndex+1)) = (A.card : ℚ)-s.card := by
  classical
  let L := upperNeighbors G r
  let T := fun i => insert i (L i)
  let A := s ∪ s.biUnion L
  let k := fun i => ArmKind.star ((L i).card-1)
  change forestH G A s.card = (∏ i ∈ s,(k i).P) ∧
    forestH G (s.biUnion L) s.card = (∏ i ∈ s,(k i).R) ∧
      (∑ i ∈ s,((k i).rIndex+1)) = (A.card : ℚ)-s.card
  have hd i (hi : i ∈ s) j (hj : j ∈ s) (hij : i ≠ j) : Disjoint (T i) (T j) :=
    disjoint_child_stars hG (hs hi) (hs hj) hij
  have ha i (hi : i ∈ s) j (hj : j ∈ s) (hij : i ≠ j)
      u (hu : u ∈ T i) v (hv : v ∈ T j) : ¬ G.Adj u v :=
    nonadjacent_child_stars hG (hs hi) (hs hj) hij hmax hu hv
  have hsub i : L i ⊆ T i := fun _ h => Finset.mem_insert_of_mem h
  have H i : i ∉ L i := fun hi => (mem_upperNeighbors.mp hi).1.ne rfl
  have hA : s.biUnion T = A := by
    ext u
    change u ∈ s.biUnion T ↔ u ∈ s ∪ s.biUnion L
    rw [Finset.mem_biUnion,Finset.mem_union,Finset.mem_biUnion]
    refine ⟨?_,?_⟩
    · rintro ⟨i,hi,hu⟩
      rcases Finset.mem_insert.mp hu with H | H
      · exact Or.inl (H.symm ▸ hi)
      · exact Or.inr ⟨i,hi,H⟩
    · rintro (hu | ⟨i,hi,hu⟩)
      · exact ⟨u,hu,Finset.mem_insert_self _ _⟩
      · exact ⟨i,hi,hsub i hu⟩
  have hSum : (∑ _ ∈ s, (1 : ℤ)) = (s.card : ℤ) := by simp
  have hLeaves (i : V) (hi : i ∈ s) : (L i).card - 1 + 1 = (L i).card := by
    exact Nat.sub_add_cancel (Finset.card_pos.mpr (hpos i hi))
  have hStar i : StarDomain G (T i) i := upperNeighbors_star hG
  have hErase i : (T i).erase i = L i := Finset.erase_insert (H i)
  refine ⟨?_,?_,?_⟩
  · rw [← hA,← hSum,forestH_disconnected_family G s T _ hd ha]
    apply Finset.prod_congr rfl
    intro i hi
    have hl : ((T i).erase i).card = (L i).card-1+1 := by rw [hErase,hLeaves i hi]
    exact StarDomain.forestH_one (hStar i) hl
  · have hb := forestH_disconnected_family G s L (fun _ => 1)
      (fun i hi j hj hn => (hd i hi j hj hn).mono (hsub i) (hsub j))
      (fun i hi j hj hn u hu v hv => ha i hi j hj hn u (hsub i hu) v (hsub j hv))
    rw [hSum] at hb
    rw [hb]
    apply Finset.prod_congr rfl
    intro i hi
    change forestH G (L i) 1 = geom 1^((L i).card-1)
    have hno := (hStar i).leaves_edgeless
    rw [hErase] at hno
    have h1 := scaleAt_nat 1
    change scaleAt 1 = (1-X : ℚ⟦X⟧)^1 at h1
    rw [forestH,h1,independenceSeries_edgeless G (L i) hno ratio,one_add_ratio_eq_geom,pow_one]
    let d := (L i).card-1
    change (1-X)*geom 1^((L i).card) = geom 1^d
    have Hc : (L i).card = d+1 := (hLeaves i hi).symm
    rw [Hc,pow_succ',← mul_assoc,q_mul_geom,one_mul]
  · have hcard : A.card = ∑ i ∈ s, (T i).card := by
      rw [← hA]
      exact Finset.card_biUnion hd
    have hSumQ : (∑ _ ∈ s, (1 : ℚ)) = (s.card : ℚ) := by simp
    rw [← hSumQ,hcard,Nat.cast_sum,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    have hc : (T i).card = (L i).card + 1 := Finset.card_insert_of_notMem (H i)
    have hL : (((L i).card - 1 : ℕ) : ℚ) + 1 = (L i).card := by exact_mod_cast hLeaves i hi
    change (((L i).card - 1 : ℕ) : ℚ)+1 = ((T i).card : ℚ) - ((1 : ℕ) : ℚ)
    rw [hc,Nat.cast_add]
    simpa only [Nat.cast_one,add_sub_cancel_right] using hL

#print axioms deepest_star_factors

end HTTrees.ForestAnalytic
