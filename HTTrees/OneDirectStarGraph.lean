module

public import HTTrees.DeepestStarFactors
public import HTTrees.DeepestStarRank
public import HTTrees.ForestAttachment
public import HTTrees.ForestOneDirectCombined

@[expose] public section

namespace HTTrees.ForestAnalytic

open PowerSeries
open scoped BigOperators PowerSeries

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}

omit [Fintype V] in
theorem forestH_singleton_one (u : V) : forestH G {u} 1 = 1 := by
  have hh := scaleAt_nat 1
  change scaleAt 1 = (1-X : ℚ⟦X⟧)^1 at hh
  rw [forestH,hh,independenceSeries_edgeless G {u}
    (by intro a ha b hb; obtain rfl := Finset.mem_singleton.mp ha
        obtain rfl := Finset.mem_singleton.mp hb; exact fun h => h.ne rfl) ratio,
    Finset.card_singleton,one_add_ratio_eq_geom,pow_one,pow_one,q_mul_geom]

/-- Separate one direct leaf from the outward star factors in the
two deletion branches of the power series. -/
theorem one_direct_graph_factors (hG : G.IsTree) {r x w : V}
    (hw : w ∈ upperNeighbors G r x) (hwL : upperNeighbors G r w = ∅)
    (hmax : ∀ u, G.dist r u ≤ G.dist r x + 2)
    (hpos : ∀ i ∈ (upperNeighbors G r x).erase w, (upperNeighbors G r i).Nonempty)
    (hlarge : ∃ i ∈ (upperNeighbors G r x).erase w, 1 < (upperNeighbors G r i).card) :
    let S := upperNeighbors G r x
    let s := S.erase w
    let B := S.biUnion (upperNeighbors G r)
    let A := S ∪ B
    let ell := fun i => (upperNeighbors G r i).card-1
    forestH G A S.card = (∏ i ∈ s,(ArmKind.star (ell i)).P) ∧
      forestH G B S.card = geom 1^((∑ i ∈ s,ell i)-1) ∧
      (∑ i ∈ s,((ell i : ℚ)+1)) = (A.card : ℚ)-S.card := by
  classical
  let S := upperNeighbors G r x
  let s := S.erase w
  let L := upperNeighbors G r
  let B := S.biUnion L
  let A := S ∪ B
  let A' := s ∪ B
  let ell := fun i => (L i).card-1
  change forestH G A S.card = (∏ i ∈ s,(ArmKind.star (ell i)).P) ∧
      forestH G B S.card = geom 1^((∑ i ∈ s,ell i)-1) ∧
      (∑ i ∈ s,((ell i : ℚ)+1)) = (A.card : ℚ)-S.card
  have hS : insert w s = S := Finset.insert_erase hw
  have hB : s.biUnion L = B := by
    have H := congrArg (fun t : Finset V => t.biUnion L) hS
    change (insert w s).biUnion L = B at H
    simpa [Finset.biUnion_insert,show L w = ∅ from hwL] using H
  have hA : insert w A' = A := by
    change insert w (s ∪ B) = S ∪ B
    rw [← Finset.insert_union,hS]
  have hwA : w ∉ A' := by
    intro H
    rcases Finset.mem_union.mp H with H | H
    · exact Finset.notMem_erase w S H
    · obtain ⟨i,hi,H⟩ := Finset.mem_biUnion.mp H
      have K := (mem_upperNeighbors.mp hw).2
      have K' := (mem_upperNeighbors.mp hi).2
      have K'' := (mem_upperNeighbors.mp H).2
      omega
  have hno : ∀ u ∈ ({w} : Finset V), ∀ v ∈ A', ¬G.Adj u v := by
    intro u hu v hv
    obtain rfl := Finset.mem_singleton.mp hu
    obtain ⟨i,hi,hv'⟩ : ∃ i ∈ s, v ∈ insert i (L i) := by
      rcases Finset.mem_union.mp hv with hv | hv
      · exact ⟨v,hv,Finset.mem_insert_self _ _⟩
      · rw [← hB] at hv
        obtain ⟨i,hi,hv⟩ := Finset.mem_biUnion.mp hv
        exact ⟨i,hi,Finset.mem_insert_of_mem hv⟩
    exact nonadjacent_child_stars hG hw (Finset.mem_of_mem_erase hi)
      (Finset.mem_erase.mp hi).1.symm hmax (Finset.mem_insert_self _ _) hv'
  have hcard : s.card+1 = S.card := Finset.card_erase_add_one hw
  have hcardZ : (s.card : ℤ)+1 = S.card := by exact_mod_cast hcard
  have hf := deepest_star_factors hG hmax s (Finset.erase_subset _ _) hpos
  have hR : forestH G B s.card = geom 1^(∑ i ∈ s,ell i) := by
    have H := hf.2.1
    change forestH G (s.biUnion L) s.card = (∏ i ∈ s,geom 1^ell i) at H
    rw [hB,Finset.prod_pow_eq_pow_sum] at H
    exact H
  have positive : 1 ≤ ∑ i ∈ s,ell i := by
    obtain ⟨i,hi,H⟩ := hlarge
    have hi' : 1 ≤ ell i := by change 1 ≤ (L i).card-1; exact Nat.le_sub_of_add_le H
    exact hi'.trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi)
  have hcA : A'.card+1 = A.card := by rw [← hA,Finset.card_insert_of_notMem hwA]
  have hcardQ : (s.card : ℚ)+1 = S.card := by exact_mod_cast hcard
  have hcAQ : (A'.card : ℚ)+1 = A.card := by exact_mod_cast hcA
  refine ⟨?_,?_,?_⟩
  · have H : A = {w} ∪ A' := by rw [Finset.singleton_union,hA]
    have H' : (S.card : ℤ) = 1+s.card := by omega
    rw [H,H',forestH_disjoint_union G (by simpa using hwA) hno,forestH_singleton_one,one_mul]
    have hf' := hf.1
    rw [hB] at hf'
    exact hf'
  · let d := (∑ i ∈ s,ell i)-1
    have hd : (∑ i ∈ s,ell i) = d+1 := (Nat.sub_add_cancel positive).symm
    rw [← hcardZ,forestH, scaleAt_add_one, mul_right_comm, ← forestH,hR,hd,pow_succ,mul_assoc,
      mul_comm (geom 1) (1-X),q_mul_geom,mul_one,Nat.add_sub_cancel]
  · have hi := hf.2.2
    rw [hB] at hi
    change (∑ i ∈ s,((ell i : ℚ)+1)) = (A'.card : ℚ)-s.card at hi
    rw [hi]
    linarith

/-- The one-direct-leaf differential branch, after excluding the
local reductions and the exceptional four-vertex arm. -/
theorem one_direct_graph_differential (hG : G.IsTree)
    (hc : ForestCoefficientComparison G) {r x z w : V} (hz : G.Adj z x)
    (hd : G.dist r z + 1 = G.dist r x)
    (hw : w ∈ upperNeighbors G r x) (hwL : upperNeighbors G r w = ∅)
    (hmax : ∀ u, G.dist r u ≤ G.dist r x + 2)
    (hpos : ∀ i ∈ (upperNeighbors G r x).erase w, (upperNeighbors G r i).Nonempty)
    (hlarge : ∃ i ∈ (upperNeighbors G r x).erase w, 1 < (upperNeighbors G r i).card)
    (hD : ((upperNeighbors G r x).erase w).card ≤
        (∑ i ∈ (upperNeighbors G r x).erase w, ((upperNeighbors G r i).card-1))+1)
    {m : ℤ} (hm : IsAdmissible G Finset.univ m)
    (IH : ∀ T : Finset V, T ⊂ Finset.univ → ∀ n : ℤ, IsAdmissible G T n →
      SmoothNN (differentialE ((T.card : ℚ)-n) (forestH G T n))) :
    SmoothNN (differentialE (((Finset.univ : Finset V).card : ℚ)-m)
      (forestH G Finset.univ m)) := by
  classical
  let D : Finset V := Finset.univ
  let S := upperNeighbors G r x
  let s := S.erase w
  let B := S.biUnion (upperNeighbors G r)
  let A := S ∪ B
  let J := Finset.univ \ insert x A
  let a : ℤ := S.card
  let n : ℤ := m-a
  let h : ℚ := (D.card : ℚ)-m
  let j : ℚ := (J.card : ℚ)-n
  let ell := fun i => (upperNeighbors G r i).card-1
  let P := forestH G J n
  let Q := forestH G (J.erase z) (n-1)
  let R := forestH G (outsideClosed G J z) (n-1)
  have he : a+n = m := by dsimp [n]; omega
  have hd' := deepest_star_attachment hG hz hd hmax
  change z ∈ J ∧ D.erase x = A ∪ J ∧
    outsideClosed G D x = B ∪ J.erase z ∧ Disjoint A J ∧ _ at hd'
  obtain ⟨hzJ,hErase,hClosed,hAJ,hAdj⟩ := hd'
  have hn : IsAdmissible G J n := deepest_star_parent_admissible hG hz hd hmax hm ⟨w,hw⟩
  have hxJ : x ∉ J := by simp [J]
  have hJ : J ⊂ D := Finset.ssubset_iff_subset_ne.mpr
    ⟨Finset.subset_univ _, fun e => hxJ (e.symm ▸ Finset.mem_univ _)⟩
  have hJz : J.erase z ⊂ D := (Finset.erase_subset _ _).trans_ssubset hJ
  have hfac := one_direct_graph_factors hG hw hwL hmax hpos hlarge
  obtain ⟨hP,hQR,_,_⟩ := parent_forest_terms hG.isAcyclic hc hzJ hn
  change P = (1-X)*Q+X*R at hP
  change CoeffNN (Q-R) at hQR
  have hEP : SmoothNN (differentialE j P) := IH J hJ n hn
  have hhcard : ((J.erase z).card : ℚ) + 1 = J.card := by
    exact_mod_cast Finset.card_erase_add_one hzJ
  have hEQ : SmoothNN (differentialE j Q) := by
    have H := IH (J.erase z) hJz (n-1) (hn.erase z)
    rw [Int.cast_sub,Int.cast_one,
      show ((J.erase z).card : ℚ)-((n : ℚ)-1) = j by dsimp [j]; linarith] at H
    exact H
  have hL : ∃ i ∈ s, 0 < ell i := by
    obtain ⟨i,hi,H⟩ := hlarge
    exact ⟨i,hi,Nat.sub_pos_of_lt H⟩
  have hindex : (∑ i ∈ s,((ell i : ℚ)+1))+j=h-1 := by
    have H := Finset.card_erase_add_one (Finset.mem_univ x)
    change (D.erase x).card+1 = D.card at H
    rw [hErase,Finset.card_union_of_disjoint hAJ] at H
    have H' : (A.card : ℚ)+(J.card : ℚ)+1 = D.card := by exact_mod_cast H
    have Hm : (a : ℚ)+(n : ℚ) = m := by exact_mod_cast he
    have Hidx : (∑ i ∈ s,((ell i : ℚ)+1)) = (A.card : ℚ)-a := hfac.2.2
    rw [Hidx]
    dsimp only [j,h]
    linarith
  have H := one_direct_stars s ell j h hL hD hindex P Q R hP
    (coeffNN_forestH hG.isAcyclic hn) (coeffNN_forestH hG.isAcyclic (hn.erase z))
    (coeffNN_forestH hG.isAcyclic (hn.outsideClosed hzJ)) hQR hEP hEQ
  have haEq : forestH G D m =
      (∏ i ∈ s,(ArmKind.star (ell i)).P)*P + X*geom 1^((∑ i ∈ s,ell i)-1)*Q := by
    rw [← he,forest_attachment_series G D A B J (Finset.mem_univ x)
      hErase hClosed Finset.subset_union_right hAJ hAdj,hfac.1,hfac.2.1]
  exact (congrArg (fun T => SmoothNN (differentialE h T)) haEq).mpr H

/-- The index requirement for the single-direct-leaf estimate follows
from the exclusion of two stars having only one leaf each. -/
theorem one_direct_graph_index_bound {I : Type*} (s : Finset I) (ell : I → ℕ)
    (h : (s.filter fun i => ell i = 0).card ≤ 1) :
    s.card ≤ (∑ i ∈ s,ell i)+1 := by
  let t := s.filter fun i => ell i ≠ 0
  have H := Finset.card_filter_add_card_filter_not (s:=s) (p:=fun i => ell i = 0)
  change (s.filter fun i => ell i = 0).card + t.card = s.card at H
  have H' : t.card ≤ ∑ i ∈ s,ell i := calc
    t.card = ∑ _ ∈ t, (1 : ℕ) := by simp
    _ ≤ ∑ i ∈ t,ell i := Finset.sum_le_sum (fun i hi =>
      Nat.pos_of_ne_zero (Finset.mem_filter.mp hi).2)
    _ ≤ ∑ i ∈ s,ell i := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun i _ _ => Nat.zero_le _)
  omega

#print axioms one_direct_graph_factors
#print axioms one_direct_graph_differential
#print axioms one_direct_graph_index_bound

end HTTrees.ForestAnalytic
