module

public import HTTrees.ExteriorTransitionFirstLarge
public import HTTrees.ExteriorDiagonalRank

@[expose] public section

namespace HTTrees.Exterior

open ExactCover

variable {V : Type} [LinearOrder V] [Fintype V]

theorem family_contraction_rank_add_mono (F : Finset (Finset V)) (v : V)
    (a : V → ℚ) (hv : a v=0) :
    familyContractionRank F a≤familyContractionRank F (fun z => a z+if z=v then 1 else 0) := by
  let : Module.Finite ℚ (E ℚ V) := Module.Finite.of_basis faceBasis
  let U0 := splitAbsent (L:=ℚ) F v
  let U1 := splitPresent (L:=ℚ) F v
  let X := U0.map (contraction a)
  let W := CycleSpace (contraction a) U1
  let b : V → ℚ := fun z => a z+if z=v then 1 else 0
  have Eq := exterior_rank_at_addition F v a hv (⊤ : Submodule ℚ (E ℚ V)) (by simp)
  have supge : Module.finrank ℚ (X ⊓ ⊤ : Submodule ℚ (E ℚ V))≤
      Module.finrank ℚ ((X ⊓ ⊤) ⊔ W : Submodule ℚ (E ℚ V)) :=
    Submodule.finrank_mono le_sup_left
  dsimp only at Eq
  obtain ⟨_,_,Ea,_,Eb⟩ := Eq
  change familyContractionRank F a≤familyContractionRank F b
  unfold familyContractionRank
  rw [Ea,show b=(fun z => a z+if z=v then 1 else 0) by rfl,Eb]
  exact Nat.add_le_add_left supge _

theorem support_covector_insert_rank_mono (F : Finset (Finset V)) (C : Finset V) (v : V) :
    familyContractionRank F (supportCovector C)≤familyContractionRank F (supportCovector (insert v C)) := by
  by_cases hv : v∈C
  · rw [Finset.insert_eq_of_mem hv]
  · have H : (supportCovector C v:ℚ)=0 := by simp [supportCovector,hv]
    have R := family_contraction_rank_add_mono F v (supportCovector C) H
    have X : (fun z => supportCovector C z+if z=v then (1:ℚ) else 0)=supportCovector (insert v C) := by
      funext z
      by_cases he : z=v
      · subst z
        simp [supportCovector,hv]
      · simp [supportCovector,he]
    rwa [X] at R

theorem support_covector_rank_mono (F : Finset (Finset V)) {C D : Finset V} (h : C⊆D) :
    familyContractionRank F (supportCovector C)≤familyContractionRank F (supportCovector D) := by
  have H (U : Finset V) :
      familyContractionRank F (supportCovector C)≤familyContractionRank F (supportCovector (U∪C)) := by
    induction U using Finset.induction_on with
    | empty => simp
    | @insert v S hv ih =>
      rw [Finset.insert_union]
      exact ih.trans (support_covector_insert_rank_mono F (S∪C) v)
  have T : (D \ C)∪C=D := by
    ext x
    simp only [Finset.mem_union,Finset.mem_sdiff]
    constructor
    · exact fun E => E.elim And.left (fun hC => h hC)
    · intro hx
      by_cases hC : x∈C
      · exact Or.inr hC
      · exact Or.inl ⟨hx,hC⟩
  simpa only [T] using H (D \ C)

#print axioms support_covector_rank_mono

/-- If an addition order has no step across the forbidden open band,
the ordered supports hit that band. -/
theorem rank_path_hits_band (f : ℕ → ℚ) (m : ℕ) {lo hi : ℚ}
    (hlo : lo≤hi) (initial : f 0≤hi) (final : lo≤f m)
    (nojump : ∀ i < m, f i<lo → f (i+1)≤hi) :
    ∃ i ≤ m, lo≤f i ∧ f i≤hi := by
  classical
  have E : ∃ (i : ℕ), i ≤ m ∧ lo ≤ f i := ⟨m,le_rfl,final⟩
  let i := Nat.find E
  obtain ⟨hi',H⟩ := Nat.find_spec E
  refine ⟨i,hi',H,?_⟩
  by_cases z : i=0
  · simpa only [z] using initial
  · have S : i-1<m := by omega
    have H' : f (i-1)<lo := by
      by_contra! h
      have W := Nat.find_min' E ⟨S.le,h⟩
      change i ≤ i-1 at W
      omega
    have F := nojump (i-1) S H'
    simpa only [show i-1+1=i by omega] using F

#print axioms rank_path_hits_band

theorem support_path_hits_band (F : Finset (Finset V)) (S : Finset V) (l : List V)
    (hu : S∪l.toFinset=Finset.univ) {lo hi : ℚ}
    (hlo : lo≤hi)
    (initial : (familyContractionRank F (supportCovector S):ℚ)≤hi)
    (final : lo≤(familyContractionRank F (supportCovector Finset.univ):ℚ))
    (noJump : ∀ i : Fin l.length,
      (familyContractionRank F (supportCovector (S∪(l.take i).toFinset)):ℚ)<lo →
      (familyContractionRank F (supportCovector (insert l[i] (S∪(l.take i).toFinset))):ℚ)≤hi) :
    ∃ (i : ℕ), i≤l.length ∧
      lo≤(familyContractionRank F (supportCovector (S∪(l.take i).toFinset)):ℚ) ∧
      (familyContractionRank F (supportCovector (S∪(l.take i).toFinset)):ℚ)≤hi := by
  let f (i : ℕ) := (familyContractionRank F (supportCovector (S∪(l.take i).toFinset)):ℚ)
  apply rank_path_hits_band f l.length hlo
  · simpa only [f,List.take_zero,List.toFinset_nil,Finset.union_empty] using initial
  · simpa only [f,List.take_length,hu] using final
  · intro i hi C
    have H := noJump ⟨i,hi⟩ C
    have eq : S∪(l.take (i+1)).toFinset=insert l[i] (S∪(l.take i).toFinset) := by
      rw [List.take_succ_eq_append_getElem hi,List.toFinset_append,List.toFinset_cons,List.toFinset_nil,Finset.insert_empty]
      ext z
      simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_singleton]
      tauto
    simpa [f,eq] using H

#print axioms support_path_hits_band

end HTTrees.Exterior
