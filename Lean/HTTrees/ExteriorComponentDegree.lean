module

public import HTTrees.ExteriorLeafHomologyDegree

@[expose] public section

namespace HTTrees.Exterior

variable {L V : Type*} [Field L] [CharZero L] [LinearOrder V]

private theorem outsideClosed_union_separated {G : SimpleGraph V} {D E : Finset V} {x : V}
    (hDE : Disjoint D E) (hn : ∀ u∈D, ∀ v∈E, ¬ G.Adj u v) (hx : x∈D) :
    outsideClosed G (D∪E) x = outsideClosed G D x ∪ E := by
  ext y
  rw [mem_outsideClosed,Finset.mem_union,Finset.mem_union,mem_outsideClosed]
  constructor
  · rintro ⟨hy,hne,hadj⟩
    exact hy.elim (fun h => Or.inl ⟨h,hne,hadj⟩) Or.inr
  · rintro (⟨hy,hne,hadj⟩ | he)
    · exact ⟨Or.inl hy,hne,hadj⟩
    · exact ⟨Or.inr he,fun e => Finset.disjoint_left.mp hDE hx (e ▸ he),hn x hx y he⟩

/-- The nonzero homology degree of a separated union adds. This proves
the forest-specific Künneth statement directly, eliminating a leaf
inside the first summand without touching the second. -/
theorem hasDegreeHomology_union_iff {G : SimpleGraph V} (hG : G.IsAcyclic)
    (a : V → L) (D E : Finset V) (hDE : Disjoint D E)
    (hn : ∀ u∈D, ∀ v∈E, ¬ G.Adj u v) (ha : ∀ x∈D, a x≠0) (k : ℕ) :
    HasDegreeHomology G (D∪E) a k ↔ ∃ i j, i+j=k ∧
      HasDegreeHomology G D a i ∧ HasDegreeHomology G E a j := by
  classical
  induction D using Finset.strongInduction generalizing k with
  | H D ih =>
    by_cases h : D.Nonempty
    · rcases forest_domain_leaf_or_isolated hG h with ⟨leaf,hl,his⟩ | ⟨leaf,hl,x,hx,hAdj,huniq⟩
      · have hall : ∀ y∈D∪E, ¬G.Adj leaf y :=
          fun y hy => (Finset.mem_union.mp hy).elim (his y) (hn leaf hl y)
        have ne₁ : ∀ j, ¬ HasDegreeHomology G D a j := by
          rintro j ⟨w,hw,hwc,hn⟩
          exact hn (contraction_exact_degree_of_isolated G D hl his a (ha leaf hl) hw hwc)
        have ne₂ : ¬ HasDegreeHomology G (D∪E) a k := by
          rintro ⟨w,hw,hwc,hn⟩
          exact hn (contraction_exact_degree_of_isolated G (D∪E) (Finset.mem_union_left _ hl)
            hall a (ha leaf hl) hw hwc)
        exact ⟨fun h => (ne₂ h).elim,fun ⟨i,_,_,hi,_⟩ => (ne₁ i hi).elim⟩
      · have hleaf : leaf∈D.erase x := Finset.mem_erase.mpr ⟨hAdj.ne,hl⟩
        have hleafU : leaf∈(D∪E).erase x :=
          Finset.mem_erase.mpr ⟨hAdj.ne,Finset.mem_union_left _ hl⟩
        have hxU : x∈D∪E := Finset.mem_union_left _ hx
        have hID : ∀ y∈D.erase x, ¬G.Adj leaf y :=
          fun y hy hadj => (Finset.mem_erase.mp hy).1 (huniq y (Finset.mem_of_mem_erase hy) hadj)
        have hIU : ∀ y∈(D∪E).erase x, ¬G.Adj leaf y := by
          intro y hy
          obtain ⟨hne,hy⟩ := Finset.mem_erase.mp hy
          exact (Finset.mem_union.mp hy).elim (fun hd => hID y (Finset.mem_erase.mpr ⟨hne,hd⟩))
            (hn leaf hl y)
        let D' := outsideClosed G D x
        have hs : D' ⊆ D := fun y hy => (mem_outsideClosed.mp hy).1
        have hss : D' ⊂ D := Finset.ssubset_iff_subset_ne.mpr
          ⟨hs, fun e => (mem_outsideClosed.mp (show x∈D' from e ▸ hx)).2.1 rfl⟩
        cases k with
        | zero =>
          refine ⟨fun H => False.elim (noDegreeZeroHomology_of_leaf hleafU hIU a (ha leaf hl) H),?_⟩
          rintro ⟨i,j,hij,H,_⟩
          have hi : i=0 := by omega
          subst i
          exact False.elim (noDegreeZeroHomology_of_leaf hleaf hID a (ha leaf hl) H)
        | succ k =>
          rw [hasDegreeHomology_closed_iff hxU hleafU hIU a (ha leaf hl),
            outsideClosed_union_separated hDE hn hx,
            ih D' hss (hDE.mono_left hs) (fun u hu => hn u (hs hu)) (fun y hy => ha y (hs hy))]
          constructor
          · rintro ⟨i,j,hij,hi,hj⟩
            exact ⟨i+1,j,by omega,(hasDegreeHomology_closed_iff hx hleaf hID a (ha leaf hl) i).mpr hi,hj⟩
          · rintro ⟨i,j,hij,hi,hj⟩
            cases i with
            | zero => exact (noDegreeZeroHomology_of_leaf hleaf hID a (ha leaf hl) hi).elim
            | succ i =>
              exact ⟨i,j,by omega,(hasDegreeHomology_closed_iff hx hleaf hID a (ha leaf hl) i).mp hi,hj⟩
    · have hD := Finset.not_nonempty_iff_eq_empty.mp h
      subst D
      rw [Finset.empty_union]
      constructor
      · intro H
        exact ⟨0,k,by omega,(hasDegreeHomology_empty_iff G a 0).mpr rfl,H⟩
      · rintro ⟨i,j,hij,hi,hj⟩
        rw [(hasDegreeHomology_empty_iff G a i).mp hi,zero_add] at hij
        exact hij ▸ hj

open scoped BigOperators

theorem hasDegreeHomology_biUnion_iff {G : SimpleGraph V} (hG : G.IsAcyclic)
    {I : Type*} (a : V → L) (S : Finset I) (D : I → Finset V)
    (hdis : ∀ i∈S, ∀ j∈S, i≠j → Disjoint (D i) (D j))
    (hno : ∀ i∈S, ∀ j∈S, i≠j → ∀ u∈D i, ∀ v∈D j, ¬ G.Adj u v)
    (ha : ∀ i∈S, ∀ x∈D i, a x≠0) (k : ℕ) :
    HasDegreeHomology G (S.biUnion D) a k ↔ ∃ deg : I → ℕ,
      (∑ i∈S,deg i)=k ∧ ∀ i∈S, HasDegreeHomology G (D i) a (deg i) := by
  classical
  induction S using Finset.induction_on generalizing k with
  | empty => simp [hasDegreeHomology_empty_iff,eq_comm (a:=k)]
  | @insert i S hi ih =>
    have hd : Disjoint (D i) (S.biUnion D) := by
      refine Finset.disjoint_left.mpr (fun x hx hy => ?_)
      obtain ⟨j,hj,hxj⟩ := Finset.mem_biUnion.mp hy
      exact Finset.disjoint_left.mp (hdis i (Finset.mem_insert_self _ _) j
        (Finset.mem_insert_of_mem hj) (fun E => hi (E ▸ hj))) hx hxj
    have Hno : ∀ u∈D i, ∀ v∈S.biUnion D, ¬ G.Adj u v := by
      intro u hu v hv
      obtain ⟨j,hj,hvj⟩ := Finset.mem_biUnion.mp hv
      exact hno i (Finset.mem_insert_self _ _) j (Finset.mem_insert_of_mem hj)
        (fun E => hi (E ▸ hj)) u hu v hvj
    have hh j := ih
      (fun p hp q hq => hdis p (Finset.mem_insert_of_mem hp) q (Finset.mem_insert_of_mem hq))
      (fun p hp q hq => hno p (Finset.mem_insert_of_mem hp) q (Finset.mem_insert_of_mem hq))
      (fun p hp => ha p (Finset.mem_insert_of_mem hp)) j
    rw [Finset.biUnion_insert,hasDegreeHomology_union_iff hG a _ _ hd Hno (ha i (Finset.mem_insert_self _ _))]
    constructor
    · rintro ⟨k₁,k₂,hk,h₁,h₂⟩
      obtain ⟨deg,hs,hdeg⟩ := (hh k₂).mp h₂
      refine ⟨fun j => if j=i then k₁ else deg j, ?_, ?_⟩
      · rw [Finset.sum_insert hi,if_pos rfl]
        have E : (∑ j∈S, (if j=i then k₁ else deg j))=∑ j∈S,deg j :=
          Finset.sum_congr rfl (fun j hj => if_neg (by rintro rfl; exact hi hj))
        rw [E,hs,hk]
      · intro j hj
        change HasDegreeHomology G (D j) a (if j=i then k₁ else deg j)
        by_cases e : j=i
        · rw [if_pos e,e]
          exact h₁
        · rw [if_neg e]
          exact hdeg j ((Finset.mem_insert.mp hj).resolve_left e)
    · rintro ⟨deg,hs,hdeg⟩
      rw [Finset.sum_insert hi] at hs
      exact ⟨deg i,_,hs,hdeg i (Finset.mem_insert_self _ _),
        (hh _).mpr ⟨deg,rfl,fun j hj => hdeg j (Finset.mem_insert_of_mem hj)⟩⟩

#print axioms hasDegreeHomology_union_iff
#print axioms hasDegreeHomology_biUnion_iff

end HTTrees.Exterior
