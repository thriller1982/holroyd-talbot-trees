module

public import HTTrees.TreeSupportComponentMarginals

@[expose] public section

namespace HTTrees.Exterior

open ExactCover

variable {V : Type} [LinearOrder V] [Fintype V]

/-- Summing the feasible marginals by their induced-core components gives
both the fractional rank bound and the component-count excess budget. -/
theorem matching_component_budget {G : SimpleGraph V} (hG : G.IsTree)
    (root : V) {r : ℕ} (hm : MinRankOn G Finset.univ (2*r)) (A : Finset V)
    (hA : ∀ v∈A, ∃ w∈A, G.Adj v w)
    (hC : ∀ v∉A, ∃ u w, u≠w ∧ G.Adj v u ∧ G.Adj v w) :
    let B : Set V := {v | v∉A}
    let J := G.induce B
    let m := ∑ c : J.ConnectedComponent, matchingCoreMass c.supp.ncard
    (2*r:ℚ)≤(A.card:ℚ)/2+m ∧
      (Nat.card J.ConnectedComponent : ℚ)+m≤2*((Fintype.card V : ℚ)-4*r) := by
  classical
  let B : Set V := {v | v∉A}
  let J := G.induce B
  let p (v : V) : ℚ := if v∈A then 1/2 else if matchingComponentSize G A v=1 then 0
    else if matchingComponentSize G A v=2 then 1/4 else 1/3
  let m := ∑ c : J.ConnectedComponent, matchingCoreMass c.supp.ncard
  change (2*r:ℚ)≤(A.card:ℚ)/2+m ∧
    (Nat.card J.ConnectedComponent : ℚ)+m≤2*((Fintype.card V : ℚ)-4*r)
  have nonempty (c : J.ConnectedComponent) : 0<c.supp.ncard := by
    exact (Set.ncard_pos (Set.toFinite _)).mpr c.nonempty_supp
  have Ecard (c : J.ConnectedComponent) :
      (Finset.univ.filter fun v : B => J.connectedComponentMk v=c).card=c.supp.ncard := by
    rw [Set.ncard_eq_toFinset_card]
    congr 1
    ext v
    simp [SimpleGraph.ConnectedComponent.mem_supp_iff]
  have Esize (v : B) : matchingComponentSize G A (v:V)=(J.connectedComponentMk v).supp.ncard := by
    unfold matchingComponentSize
    rw [dif_pos (show (v:V)∉A from v.property)]
    exact Ecard _
  have Ecore : (∑ v : B,p v)=m := by
    rw [← Finset.sum_fiberwise Finset.univ J.connectedComponentMk (fun v : B => p v)]
    apply Finset.sum_congr rfl
    intro c _
    let k := c.supp.ncard
    let f : ℚ := if k=1 then 0 else if k=2 then 1/4 else 1/3
    have H (v : B) (hv : v∈Finset.univ.filter fun v : B => J.connectedComponentMk v=c) : p v=f := by
      have C := (Finset.mem_filter.mp hv).2
      simp only [p,if_neg v.property,Esize,C,f,k]
    rw [Finset.sum_congr rfl H,Finset.sum_const,Ecard,nsmul_eq_mul]
    change (k:ℚ)*f=matchingCoreMass k
    unfold f matchingCoreMass
    have K := nonempty c
    change 0<k at K
    by_cases h : k=1
    · norm_num [h]
    · have h' : ¬k≤1 := by omega
      by_cases e : k=2
      · norm_num [e]
      · simp [h,h',e,div_eq_mul_inv]
  have EA : (∑ v∈A,p v)=(A.card:ℚ)/2 := by
    calc
      _ = ∑ _v∈A,(1/2:ℚ) := Finset.sum_congr rfl (fun v hv => if_pos hv)
      _ = _ := by simp [div_eq_mul_inv]
  have hSum : (∑ v∈Finset.univ \ A,p v)=(∑ v : B,p v) :=
    Finset.sum_subtype _ (fun x => by simp [B]) p
  have W : (∑ v : V,p v)=(A.card:ℚ)/2+m := by
    rw [← Finset.sum_sdiff (Finset.subset_univ A),hSum,Ecore,EA,add_comm]
  have Bnd := matching_component_marginals_actual hG root hm A hA hC
  change (2*r:ℚ)≤∑ v,p v at Bnd
  rw [W] at Bnd
  refine ⟨Bnd,?_⟩
  have key := matching_core_mass_total (Finset.univ : Finset J.ConnectedComponent) (fun c => c.supp.ncard)
    (fun c _ => nonempty c)
  have Sum := J.sum_connectedComponent_ncard_supp
  have SumQ : (∑ c : J.ConnectedComponent,(c.supp.ncard:ℚ))=Nat.card B := by exact_mod_cast Sum
  have Hcard : Fintype.card B + A.card=Fintype.card V := by
    change Fintype.card {v : V // v∉A} + A.card=Fintype.card V
    rw [Fintype.card_subtype_compl (fun v => v∈A),Fintype.card_coe]
    exact Nat.sub_add_cancel (Finset.card_le_univ A)
  have Hcard' : (Nat.card B:ℚ)+A.card=Fintype.card V := by
    rw [Nat.card_eq_fintype_card]
    exact_mod_cast Hcard
  rw [Finset.card_univ,SumQ,← Nat.card_eq_fintype_card] at key
  change (Nat.card J.ConnectedComponent:ℚ)+m≤2*((Nat.card B:ℚ)-2*m) at key
  linarith only [key,Bnd,Hcard']

#print axioms matching_component_budget

end HTTrees.Exterior
