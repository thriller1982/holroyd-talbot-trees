module

public import HTTrees.TreeJ2CutAssembly

@[expose] public section

namespace HTTrees.Exterior

open ExactCover

variable {V : Type} [LinearOrder V] [Fintype V]

theorem j2_rank_accounting {G : SimpleGraph V} {D : Finset V} {F : Finset (Finset V)} {k : ℕ}
    (hF : ∀ s∈F, s∈degreeFaces G D (k+2)) (v : V) (a : V→ℚ) (ha : a v=0) :
    let X := transitionX F v a
    let Y := transitionY F v a
    let W := transitionW F v a
    let Z := transitionV F v a
    let U := transitionX₀ G D F v a k
    let x₀ := Module.finrank ℚ U
    let x₁ := Module.finrank ℚ X-x₀
    let y := Module.finrank ℚ Y
    let z := Module.finrank ℚ Z
    let w := Module.finrank ℚ W
    let u' := Module.finrank ℚ ↥(U⊔Z : Submodule ℚ (E ℚ V))
    let i' := Module.finrank ℚ ↥(U⊓Z : Submodule ℚ (E ℚ V))
    F.card=y+w+x₁+x₀+z ∧ x₀+z=u'+i' ∧
      familyContractionRank F a=y+x₁+x₀ ∧
      familyContractionRank F (supportCovector {v})=y+z ∧
      familyContractionRank F (fun w : V => a w+if w=v then 1 else 0)=y+x₁+u' ∧
      Module.finrank ℚ ↥(X⊔Z : Submodule ℚ (E ℚ V))=x₁+u' := by
  letI : Module.Finite ℚ (E ℚ V) := Module.Finite.of_basis faceBasis
  let Lk := degreeSpace (K:=ℚ) G (outsideClosed G D v) (k+1)
  have ZL : transitionV F v a≤Lk := (transition_space_memberships hF v a).2.2.2.trans inf_le_left
  have H := exterior_rank_at_addition F v a ha Lk ZL
  change _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _
  refine ⟨H.1,H.2.1,H.2.2.1,?_,H.2.2.2.2,?_⟩
  · rw [familyContractionRank_singleton]
    exact H.2.2.2.1
  · let X := transitionX F v a
    let Z := transitionV F v a
    let U := transitionX₀ G D F v a k
    have K : Module.finrank ℚ ↥(X⊔Z : Submodule ℚ (E ℚ V))+Module.finrank ℚ U =
        Module.finrank ℚ X + Module.finrank ℚ ↥(U⊔Z : Submodule ℚ (E ℚ V)) :=
      finrank_sup_cut (X:=X) ZL
    have B : Module.finrank ℚ U≤Module.finrank ℚ X :=
      Submodule.finrank_mono (inf_le_left : U≤X)
    change Module.finrank ℚ ↥(X⊔Z : Submodule ℚ (E ℚ V)) =
      (Module.finrank ℚ X-Module.finrank ℚ U)+Module.finrank ℚ ↥(U⊔Z : Submodule ℚ (E ℚ V))
    omega

omit [Fintype V] in
theorem supportCovector_add_new_coordinate {C : Finset V} {v : V} (hv : v∉C) :
    (fun z => (supportCovector (L:=ℚ) C z)+if z=v then 1 else 0) = supportCovector (insert v C) := by
  classical
  funext z
  by_cases H : z=v
  · subst z
    simp [supportCovector,hv]
  · simp [supportCovector,H]

#print axioms j2_rank_accounting
#print axioms supportCovector_add_new_coordinate

end HTTrees.Exterior
