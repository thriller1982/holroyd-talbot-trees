module

public import HTTrees.ExteriorCrossParts
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

@[expose] public section

namespace HTTrees.Exterior

open scoped BigOperators

variable {L V : Type*} [Field L] [LinearOrder V]

noncomputable def faceCoeff (u : E L V) (s : Finset V) : L := faceBasis.repr u s

def weight (w : V → ℕ) (s : Finset V) : ℕ := ∑ x ∈ s, w x

def StrictLead (w : V → ℕ) (u : E L V) (s : Finset V) : Prop :=
  faceCoeff u s ≠ 0 ∧ ∀ t, t ≠ s → faceCoeff u t ≠ 0 → weight w t < weight w s

theorem basis_mul_disjoint_nonzero_coefficient {s t : Finset V} (h : Disjoint s t) :
    ∃ c : L, c ≠ 0 ∧ faceBasis (K := L) s * faceBasis t = c • faceBasis (s ∪ t) := by
  let bs : Module.Basis V L (VertexSpace L V) := Finsupp.basisSingleOne
  let S : Set.powersetCard V s.card := Set.powersetCard.ofCard (s := s) rfl
  let T : Set.powersetCard V t.card := Set.powersetCard.ofCard (s := t) rfl
  have H := ExteriorAlgebra.basis_mul_of_disjoint bs S T h
  change faceBasis s * faceBasis t =
    (Set.powersetCard.permOfDisjoint (s := S) (t := T) h).sign • faceBasis (s.disjUnion t h) at H
  rw [Finset.disjUnion_eq_union] at H
  rcases Int.units_eq_one_or (Set.powersetCard.permOfDisjoint (s := S) (t := T) h).sign with hσ | hσ
  · exact ⟨1,one_ne_zero,by simpa [hσ] using H⟩
  · refine ⟨-1,neg_ne_zero.mpr one_ne_zero,?_⟩
    simpa [hσ] using H

private theorem faceCoeff_expansion [Fintype V] (u v : E L V) (P : Finset V) :
    faceCoeff (u*v) P =
      ∑ s : Finset V, ∑ t : Finset V,
        (faceCoeff u s * faceCoeff v t) * faceCoeff (faceBasis s * faceBasis t) P := by
  have h : u*v = ∑ s : Finset V, ∑ t : Finset V,
      (faceCoeff u s * faceCoeff v t) • (faceBasis s * faceBasis t) := by
    conv_lhs => rw [← (faceBasis (K := L)).sum_repr u, ← (faceBasis (K := L)).sum_repr v]
    simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, Finset.smul_sum, smul_smul, faceCoeff]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro s _
    apply Finset.sum_congr rfl
    intro t _
    rw [mul_comm]
  rw [h]
  simp only [faceCoeff, map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul]

/-- Disjoint leading monomials cannot cancel, for any additive weights
that distinguish those leading terms strictly from all other support terms. -/
theorem wedge_ne_zero_of_disjoint_leads [Fintype V] {w : V → ℕ} {u v : E L V}
    {S T : Finset V} (hu : StrictLead w u S) (hv : StrictLead w v T) (hd : Disjoint S T) :
    u*v ≠ 0 := by
  classical
  intro hzero
  have main := faceCoeff_expansion u v (S ∪ T)
  have noOther {s t : Finset V} (hne : s ≠ S ∨ t ≠ T) :
      (faceCoeff u s * faceCoeff v t) * faceCoeff (faceBasis s * faceBasis t) (S ∪ T) = 0 := by
    by_cases hz₁ : faceCoeff u s = 0
    · simp [hz₁]
    by_cases hz₂ : faceCoeff v t = 0
    · simp [hz₂]
    by_cases hst : Disjoint s t
    · obtain ⟨c,_,hc⟩ := basis_mul_disjoint_nonzero_coefficient (L := L) hst
      have hws : weight w s ≤ weight w S := by
        by_cases e : s = S
        · simp [e]
        · exact (hu.2 s e hz₁).le
      have hwt : weight w t ≤ weight w T := by
        by_cases e : t = T
        · simp [e]
        · exact (hv.2 t e hz₂).le
      have hwst : weight w (s∪t) < weight w (S∪T) := by
        rw [weight, weight, Finset.sum_union hst, Finset.sum_union hd]
        change weight w s + weight w t < weight w S + weight w T
        rcases hne with h | h
        · exact Nat.add_lt_add_of_lt_of_le (hu.2 s h hz₁) hwt
        · exact Nat.add_lt_add_of_le_of_lt hws (hv.2 t h hz₂)
      have hneq : S ∪ T ≠ s ∪ t := fun e => (ne_of_lt hwst) (congrArg (weight w) e.symm)
      simp [hc, faceCoeff, hneq]
    · simp [basis_mul_eq_zero (K := L) hst, faceCoeff]
  rw [Finset.sum_eq_single S] at main
  · rw [Finset.sum_eq_single T] at main
    · obtain ⟨c,hc,hbasis⟩ := basis_mul_disjoint_nonzero_coefficient (L := L) hd
      rw [hzero,hbasis] at main
      have hh : (faceCoeff u S * faceCoeff v T) * c = 0 := by simpa [faceCoeff] using main.symm
      exact (mul_ne_zero (mul_ne_zero hu.1 hv.1) hc) hh
    · intro t _ h
      exact noOther (Or.inr h)
    · simp
  · intro s hs hne
    exact Finset.sum_eq_zero fun t _ => noOther (Or.inl hne)
  · simp

theorem leading_cross_of_wedgeZero [Fintype V] {U W : Submodule L (E L V)} {w : V → ℕ}
    (h : WedgeZero U W) {S T : Finset V}
    (hs : ∃ u ∈ U, StrictLead w u S) (ht : ∃ v ∈ W, StrictLead w v T) :
    ¬ Disjoint S T := by
  intro hd
  obtain ⟨u,hu,hu'⟩ := hs
  obtain ⟨v,hv,hv'⟩ := ht
  exact wedge_ne_zero_of_disjoint_leads hu' hv' hd (h u hu v hv)

#print axioms leading_cross_of_wedgeZero

end HTTrees.Exterior
