module

public import HTTrees.ExteriorLeading
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section

namespace HTTrees.Exterior

open scoped BigOperators

variable {L V : Type*} [Field L] [LinearOrder V] [Fintype V]

noncomputable def faceCoeffMap (s : Finset V) : E L V →ₗ[L] L where
  toFun u := faceCoeff u s
  map_add' u v := by simp [faceCoeff]
  map_smul' c u := by simp [faceCoeff]

omit [Fintype V] in
@[simp] theorem faceCoeffMap_apply (s : Finset V) (u : E L V) :
    faceCoeffMap s u = faceCoeff u s := rfl

noncomputable def pivots (w : V → ℕ) (U : Submodule L (E L V)) : Finset (Finset V) := by
  classical
  exact Finset.univ.filter fun s => ∃ u ∈ U, StrictLead w u s

@[simp] theorem mem_pivots {w : V → ℕ} {U : Submodule L (E L V)} {s : Finset V} :
    s ∈ pivots w U ↔ ∃ u ∈ U, StrictLead w u s := by
  classical
  simp [pivots]

omit [Fintype V] in
theorem exists_strictLead (w : V → ℕ) (hw : Function.Injective (weight w))
    {u : E L V} (hu : u ≠ 0) : ∃ s, StrictLead w u s := by
  classical
  let R := (faceBasis (K := L)).repr u
  have hn : R.support.Nonempty := by
    by_contra hn
    have hz := Finsupp.support_eq_empty.mp (Finset.not_nonempty_iff_eq_empty.mp hn)
    exact hu ((faceBasis (K := L)).repr.injective (hz.trans (map_zero _).symm))
  obtain ⟨s,hs,hmax⟩ := Finset.exists_max_image R.support (weight w) hn
  refine ⟨s,Finsupp.mem_support_iff.mp hs,fun t ht htz => ?_⟩
  exact lt_of_le_of_ne (hmax t (Finsupp.mem_support_iff.mpr htz)) fun e => ht (hw e)

noncomputable def pivotRep (w : V → ℕ) (U : Submodule L (E L V))
    (p : pivots w U) : U :=
  ⟨(mem_pivots.mp p.property).choose, (mem_pivots.mp p.property).choose_spec.1⟩

private theorem strictLead_pivotRep (w : V → ℕ) (U : Submodule L (E L V))
    (p : pivots w U) : StrictLead w (pivotRep w U p : E L V) p :=
  (mem_pivots.mp p.property).choose_spec.2

omit [Fintype V] in
theorem linearIndependent_of_distinct_leads {I : Type*} [Fintype I] (w : V → ℕ)
    (u : I → E L V) (s : I → Finset V) (hs : Function.Injective s)
    (hlead : ∀ i, StrictLead w (u i) (s i)) : LinearIndependent L u := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro g hsum i
  by_contra hgi
  let S := (Finset.univ : Finset I).filter (fun j => g j ≠ 0)
  have hn : S.Nonempty := ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hgi⟩⟩
  obtain ⟨p,hp,hmax⟩ := Finset.exists_max_image S (fun p => weight w (s p)) hn
  have hp0 : g p ≠ 0 := (Finset.mem_filter.mp hp).2
  let f : E L V →ₗ[L] L := faceCoeffMap (s p)
  have H := congrArg f hsum
  simp only [map_sum,map_smul,map_zero,smul_eq_mul] at H
  have hterm (q : I) (hne : q ≠ p) : g q * f (u q) = 0 := by
    by_cases hq : g q = 0
    · simp [hq]
    have hh : f (u q) = 0 := by
      change faceCoeff (u q) (s p) = 0
      by_contra hnz
      have hnp : s p ≠ s q := fun e => hne (hs e.symm)
      have hlt := (hlead q).2 _ hnp hnz
      exact (not_lt_of_ge (hmax q (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hq⟩))) hlt
    rw [hh,mul_zero]
  rw [Finset.sum_eq_single p] at H
  · exact (mul_ne_zero hp0 (hlead p).1) H
  · intro j _ hj
    exact hterm j hj
  · simp

theorem linearIndependent_pivotRep (w : V → ℕ) (U : Submodule L (E L V)) :
    LinearIndependent L (pivotRep w U) := by
  exact LinearIndependent.of_comp U.subtype (linearIndependent_of_distinct_leads w
    (fun p => (pivotRep w U p : E L V)) Subtype.val
    Subtype.val_injective (strictLead_pivotRep w U))

private noncomputable def restrictPivot (w : V → ℕ) (U : Submodule L (E L V)) :
    U →ₗ[L] ((pivots w U) → L) :=
  LinearMap.pi fun p => (faceCoeffMap (p : Finset V)).comp U.subtype

private theorem restrictPivot_injective (w : V → ℕ) (U : Submodule L (E L V))
    (hw : Function.Injective (weight w)) : Function.Injective (restrictPivot w U) := by
  intro u v huv
  by_contra hn
  have hu : ((u-v : U) : E L V) ≠ 0 := fun h => (sub_ne_zero.mpr hn) (Subtype.ext h)
  obtain ⟨p,hp⟩ := exists_strictLead w hw hu
  let t : pivots w U := ⟨p, mem_pivots.mpr ⟨_,(u-v).property,hp⟩⟩
  have H : restrictPivot w U (u-v) = 0 := by rw [map_sub,huv,sub_self]
  exact hp.1 (congrFun H t)

/-- The number of initial pivot monomials is the dimension of the subspace. -/
theorem card_pivots (w : V → ℕ) (U : Submodule L (E L V))
    (hw : Function.Injective (weight w)) :
    (pivots w U).card = Module.finrank L U := by
  classical
  let finite : Module.Finite L (E L V) := Module.Finite.of_basis (faceBasis : Module.Basis (Finset V) L (E L V))
  have hl := (linearIndependent_pivotRep w U).fintype_card_le_finrank
  have hr := LinearMap.finrank_le_finrank_of_injective (restrictPivot_injective w U hw)
  rw [Module.finrank_pi, Fintype.card_coe] at hr
  rw [Fintype.card_coe] at hl
  exact Nat.le_antisymm hl hr

/-- A basis realizing all initial pivot monomials. -/
noncomputable def pivotBasis (w : V → ℕ) (U : Submodule L (E L V))
    (hw : Function.Injective (weight w)) : Module.Basis (pivots w U) L U := by
  let finite : Module.Finite L (E L V) := Module.Finite.of_basis (faceBasis : Module.Basis (Finset V) L (E L V))
  exact basisOfLinearIndependentOfCardEqFinrank' (pivotRep w U) (linearIndependent_pivotRep w U)
    ((Fintype.card_coe (pivots w U)).trans (card_pivots w U hw))

theorem strictLead_pivotBasis (w : V → ℕ) (U : Submodule L (E L V))
    (hw : Function.Injective (weight w)) (p : pivots w U) :
    StrictLead w (pivotBasis w U hw p : E L V) p := by
  simp only [pivotBasis,coe_basisOfLinearIndependentOfCardEqFinrank']
  exact strictLead_pivotRep w U p

theorem pivots_mono (w : V → ℕ) {U W : Submodule L (E L V)} (h : U ≤ W) :
    pivots w U ⊆ pivots w W := by
  intro s hs
  obtain ⟨u,hu,hu'⟩ := mem_pivots.mp hs
  exact mem_pivots.mpr ⟨u,h hu,hu'⟩

theorem pivots_cross_of_wedgeZero {w : V → ℕ} {U W : Submodule L (E L V)}
    (h : WedgeZero U W) {S T : Finset V} (hs : S ∈ pivots w U) (ht : T ∈ pivots w W) :
    ¬ Disjoint S T :=
  leading_cross_of_wedgeZero h (mem_pivots.mp hs) (mem_pivots.mp ht)

#print axioms card_pivots

end HTTrees.Exterior
