module

public import HTTrees.ExteriorHomotopy

@[expose] public section

namespace HTTrees.Exterior

open scoped BigOperators

variable {K V : Type*} [CommRing K] [LinearOrder V]

noncomputable def degreeFaces (G : SimpleGraph V) (D : Finset V) (r : ℕ) :
    Finset (Finset V) :=
  (independentFaces G D).filter (fun s => s.card = r)

@[simp] theorem mem_degreeFaces {G : SimpleGraph V} {D s : Finset V} {r : ℕ} :
    s ∈ degreeFaces G D r ↔ s ⊆ D ∧ Independent G s ∧ s.card = r := by
  simp [degreeFaces, and_assoc]

noncomputable def degreeSpace (G : SimpleGraph V) (D : Finset V) (r : ℕ) :
    Submodule K (E K V) := faceSpan (degreeFaces G D r)

theorem contraction_mem_degreeSpace (G : SimpleGraph V) (D : Finset V)
    (a : V → K) (r : ℕ) {w : E K V} (hw : w ∈ degreeSpace G D (r + 1)) :
    contraction a w ∈ degreeSpace G D r := by
  induction hw using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨s,hs,rfl⟩ := hu
    rw [contraction_basis]
    apply Submodule.sum_mem
    intro v hv
    obtain ⟨hsub,hInd,hcard⟩ := mem_degreeFaces.mp hs
    apply Submodule.smul_mem
    apply basis_mem_faceSpan
    refine mem_degreeFaces.mpr
      ⟨(Finset.erase_subset _ _).trans hsub, hInd.mono (Finset.erase_subset _ _), ?_⟩
    rw [Finset.card_erase_of_mem hv,hcard]
    omega
  | zero => simp
  | add x y _ _ hx hy => exact map_add (contraction a) x y ▸ Submodule.add_mem _ hx hy
  | smul r x _ hx => exact map_smul (contraction a) r x ▸ Submodule.smul_mem _ r hx

theorem contraction_degree_zero (G : SimpleGraph V) (D : Finset V)
    (a : V → K) {w : E K V} (hw : w ∈ degreeSpace G D 0) : contraction a w = 0 := by
  induction hw using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨s,hs,rfl⟩ := hu
    obtain rfl := Finset.card_eq_zero.mp (mem_degreeFaces.mp hs).2.2
    simp
  | zero => simp
  | add x y _ _ hx hy => simp [hx,hy]
  | smul r x _ hx => simp [hx]

theorem insertOperator_mem_next_degree_of_isolated (G : SimpleGraph V) (D : Finset V)
    {x : V} (hx : x ∈ D) (hi : ∀ y ∈ D, ¬ G.Adj x y)
    {r : ℕ} {w : E K V} (hw : w ∈ degreeSpace G D r) :
    insertOperator K x w ∈ degreeSpace G D (r + 1) := by
  induction hw using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨s,hs,rfl⟩ := hu
    rw [insertOperator_basis]
    split
    · exact Submodule.zero_mem _
    · rename_i hnx
      obtain ⟨hsub, hInd, hc⟩ := mem_degreeFaces.mp hs
      exact Submodule.smul_mem _ _ (basis_mem_faceSpan (mem_degreeFaces.mpr
        ⟨Finset.insert_subset_iff.mpr ⟨hx,hsub⟩,
          independent_insert_iff.mpr ⟨hInd, fun y hy => hi y (hsub hy)⟩,
          (Finset.card_insert_of_notMem hnx).trans (congrArg (· + 1) hc)⟩))
  | zero => simp
  | add z y _ _ hz hy => exact map_add (insertOperator K x) z y ▸ Submodule.add_mem _ hz hy
  | smul c z _ hz => exact map_smul (insertOperator K x) c z ▸ Submodule.smul_mem _ c hz

theorem contraction_exact_degree_of_isolated {L : Type*} [Field L]
    (G : SimpleGraph V) (D : Finset V) {x : V} (hx : x ∈ D)
    (hi : ∀ y ∈ D, ¬ G.Adj x y) (a : V → L) (ha : a x ≠ 0)
    {r : ℕ} {w : E L V} (hw : w ∈ degreeSpace G D r) (hz : contraction a w = 0) :
    ∃ z ∈ degreeSpace G D (r + 1), contraction a z = w := by
  refine ⟨(a x)⁻¹ • insertOperator L x w,
    Submodule.smul_mem _ _ (insertOperator_mem_next_degree_of_isolated G D hx hi hw), ?_⟩
  have h := contraction_insert a x w
  rw [hz, map_zero, add_zero] at h
  rw [map_smul, h, smul_smul, inv_mul_cancel₀ ha, one_smul]

#print axioms contraction_exact_degree_of_isolated

end HTTrees.Exterior
