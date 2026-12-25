module

public import HTTrees.TreeJ7MergedCut
public import HTTrees.TreeJ7CrossPairs

@[expose] public section

namespace HTTrees.Exterior

open ForestAnalytic

/-- All four J7 cuts with the complementary parts already ordered.
Only one near-cross term is used, at the distinguished first cut. -/
theorem j7_four_cross_cuts {n k : ℕ} (hk : 2≤k) (hn : 2*k+1≤n)
    (A B C : ExteriorAmbient n)
    (hA : A.HasDepth (2*k+1)) (hB : B.HasDepth (2*k+1)) (hC : C.HasDepth (2*k+1))
    (X₀ X₁ X₂ X₃ W₀ W₁ W₂ W₃ New : Submodule ℚ (E ℚ (Fin n)))
    (hx₀ : X₀≤A.rational.piece (k-1)) (hx₁ : X₁≤A.rational.piece k)
    (hx₂ : X₂≤B.rational.piece k) (hx₃ : X₃≤B.rational.piece (k+1))
    (hw₀ : W₀≤B.rational.piece (k+2)) (hw₁ : W₁≤B.rational.piece (k+1))
    (hw₂ : W₂≤A.rational.piece (k+1)) (hw₃ : W₃≤A.rational.piece k)
    (hnew : New≤C.rational.piece k)
    (h₀ : WedgeZero X₀ W₀) (h₁ : WedgeZero X₁ W₁)
    (h₂ : WedgeZero X₂ W₂) (h₃ : WedgeZero X₃ W₃) (hN : WedgeZero New W₀) :
    ∃ (s₀ s₁ s₂ s₃ : ℚ),
      (0≤s₀ ∧ s₀≤1) ∧ (0≤s₁ ∧ s₁≤1) ∧ (0≤s₂ ∧ s₂≤1) ∧ (0≤s₃ ∧ s₃≤1) ∧
      (Module.finrank ℚ X₀:ℚ)≤A.atomicCutMass (k-1) (k+2) s₀ ∧
      (Module.finrank ℚ X₁:ℚ)≤A.atomicCutMass k (k+1) s₁ ∧
      (Module.finrank ℚ X₂:ℚ)≤B.atomicCutMass k (k+1) s₂ ∧
      (Module.finrank ℚ X₃:ℚ)≤B.atomicCutMass (k+1) k s₃ ∧
      (Module.finrank ℚ W₀:ℚ)≤B.atomicCutMass (k+2) (k-1) (1-s₀)+B.cutError (k+2) (k-1) ∧
      (Module.finrank ℚ W₁:ℚ)≤B.atomicCutMass (k+1) k (1-s₁) ∧
      (Module.finrank ℚ W₂:ℚ)≤A.atomicCutMass (k+1) k (1-s₂) ∧
      (Module.finrank ℚ W₃:ℚ)≤A.atomicCutMass k (k+1) (1-s₃) ∧
      (Module.finrank ℚ New:ℚ)≤C.atomicCutMass k (k+1) s₀+C.cutError k (k+1) := by
  obtain ⟨s₀,d₀,A₀,New₀,B₀⟩ :=
    j7_merged_first_cut hk hn A B C hA hB hC hx₀ hw₀ hnew h₀ hN
  have E : k+(k+1)=2*k+1 := by omega
  have E' : k+1+k=2*k+1 := by omega
  obtain ⟨s₁,d₁,A₁,B₁⟩ := A.atomic_cross_cut B (by omega : 0<k) (by omega : 0<k+1)
    (E.symm ▸ hn) (E.symm ▸ hA) (E.symm ▸ hB) hx₁ hw₁ h₁
  obtain ⟨s₂,d₂,A₂,B₂⟩ := B.atomic_cross_cut A (by omega : 0<k) (by omega : 0<k+1)
    (E.symm ▸ hn) (E.symm ▸ hB) (E.symm ▸ hA) hx₂ hw₂ h₂
  obtain ⟨s₃,d₃,A₃,B₃⟩ := B.atomic_cross_cut A (by omega : 0<k+1) (by omega : 0<k)
    (E'.symm ▸ hn) (E'.symm ▸ hB) (E'.symm ▸ hA) hx₃ hw₃ h₃
  exact ⟨s₀,s₁,s₂,s₃,d₀,d₁.bounds,d₂.bounds,d₃.bounds,A₀,A₁,A₂,A₃,B₀,B₁,B₂,B₃,New₀⟩

#print axioms j7_four_cross_cuts

end HTTrees.Exterior
